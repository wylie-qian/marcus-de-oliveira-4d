"""Render and optionally check the original two targets under the finite section budgets."""

from argparse import ArgumentParser
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from OriginalEntries import TARGETS
from standalone.proof_syntax import standard
from standalone.source import selected_modules
from verify import ALLOWED, FC, HERE, check_pins


H2, PARENT = (target for _, target in TARGETS)
NAMESPACE = "OMA.MDO4.FiniteSectionBridge"
HYPOTHESES = """(closed : CompactSupportCover.ClosedRows)
    (full : ∀ j : Fin 103, BudgetSymmetry.BudgetOn (SectionSupportTable.activeSet (SixSectionData.axes j)))"""
CASES = (
    ("finite-h2", "ConditionalFiniteH2ReusedParameter", "originalH2", H2, False),
    ("finite-parent", "ConditionalFiniteParentReusedParameter", "parent", PARENT, True),
)


def discover_roots(build, directory, memory):
    source = (HERE / "OriginalDependencies.lean").read_text(encoding="utf8")
    lo = source.index("  let mut requests")
    hi = source.index("  for (roots, label", lo)
    roots = """  let shared := [``OMA.MDO4.SevenContactTarget.remaining_H2_of_canonical_budget_support,
    ``OMA.MDO4.CurveContactGrowth.grow_below_seven, ``OMA.MDO4.CompactSupportCover.canonical_of_six,
    ``OMA.MDO4.SixBudgetTable.row_of_residual]
  let requests := [(shared,"finite-h2",false,fullDir),
    (shared ++ [``OMA.MDO4.four_of_remaining_H2],"finite-parent",true,fullDir)]
"""
    audit = directory / "FiniteRoots.lean"
    audit.write_text(source[:lo] + roots + source[hi:], encoding="utf8", newline="\n")
    subprocess.run(
        ["lake", "env", "lean", "-j1", f"--memory={memory}", str(audit)],
        cwd=FC, env={**os.environ, "LEAN_PATH": str(build), "MDO4_INVENTORY_DIR": str(directory)},
        check=True,
    )


def replace_once(source, old, new, count=1):
    if source.count(old) != count:
        raise ValueError(f"Unexpected occurrence count for {old!r} in the selected proof")
    return source.replace(old, new)


def forward_curve_parameter(source):
    """Use the finite polynomial parameter already furnished by curve selection."""
    start = source.find("private theorem exists_noether_parameter")
    if start < 0:
        return source
    end = source.index("theorem good_points_dense_curve", start)
    source = source[:start] + source[end:]
    source = replace_once(
        source, "    (hQ : ringKrullDim (Poly ⧸ Q) = 1) (f : Poly) (hf : f ∉ Q)",
        """    (hQ : ringKrullDim (Poly ⧸ Q) = 1)
    (g : Polynomial ℂ →ₐ[ℂ] (Poly ⧸ Q)) (hginj : Function.Injective g) (hgfin : g.Finite)
    (f : Poly) (hf : f ∉ Q)""",
    )
    source = replace_once(source, "  obtain ⟨g,hginj,hgfin⟩ := exists_noether_parameter Q hQ\n", "")
    parameter = """
    (parameter : Polynomial ℂ →ₐ[ℂ] (Poly ⧸ Q))
    (param_inj : Function.Injective parameter) (param_fin : parameter.Finite)
"""
    for name in ("nearby_good_point", "gain_on_curve"):
        signature = f"private theorem {name} {{Q : Ideal Poly}} [Q.IsPrime] (hQ : ringKrullDim (Poly ⧸ Q) = 1)"
        source = replace_once(source, signature + "\n", signature + parameter)
    source = replace_once(
        source, "AffineCurveDensity.good_points_dense_curve Q hQ g hg x hx",
        "AffineCurveDensity.good_points_dense_curve Q hQ parameter param_inj param_fin g hg x hx",
    )
    source = replace_once(
        source, "nearby_good_point hQ hx hmax hpos _ hDbad",
        "nearby_good_point hQ parameter param_inj param_fin hx hmax hpos _ hDbad",
    )
    source = replace_once(
        source, "  obtain ⟨Q, hQprime, hPQ, hQx, hQ, _⟩ :=",
        "  obtain ⟨Q, hQprime, hPQ, hQx, hQ, parameter, param_inj, param_fin⟩ :=",
    )
    return replace_once(
        source, "gain_on_curve hQ U p x hx hmax hpos hfix",
        "gain_on_curve hQ parameter param_inj param_fin U p x hx hmax hpos hfix", 2,
    )


def render(build, inventory, ordinary, parent):
    header, modules = selected_modules(build, inventory, ordinary, parent, include_solution=False)
    bridge = f"""namespace {NAMESPACE}

theorem originalH2 {HYPOTHESES} : {H2} := by
  apply SevenContactTarget.remaining_H2_of_canonical_budget_support CurveContactGrowth.grow_below_seven
  apply CompactSupportCover.canonical_of_six closed
  intro S hS
  obtain ⟨j,rfl⟩ := SixBudgetTable.row_of_residual S hS
  exact full j

"""
    if parent:
        bridge += f"""theorem parent {HYPOTHESES} : {PARENT} := four_of_remaining_H2 (originalH2 closed full)

"""
    return forward_curve_parameter(standard(header + "".join(modules.values()) + bridge + f"end {NAMESPACE}\n"))


def verify_standalone(data, audit, name, target, memory):
    guard = f"""
namespace {NAMESPACE}
example {HYPOTHESES} : _root_.{target} := {name} closed full
#print axioms _root_.{NAMESPACE}.{name}
end {NAMESPACE}
"""
    audit.write_bytes(data + guard.encode("utf8"))
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    start = monotonic()
    run = subprocess.run(
        ["lake", "env", "lean", "-j1", f"--memory={memory}", str(audit)],
        cwd=FC, env=env, encoding="utf8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    theorem = f"{NAMESPACE}.{name}"
    matches = re.findall(rf"'{re.escape(theorem)}' depends on axioms:\s*\[([^\]]+)\]", run.stdout)
    pure = f"'{theorem}' does not depend on any axioms" in run.stdout
    if run.returncode or len(matches) + int(pure) != 1:
        raise RuntimeError(run.stdout)
    axioms = {axiom.strip() for axiom in matches[0].split(",")} if matches else set()
    if not axioms <= ALLOWED:
        raise ValueError(f"Unexpected axioms for {theorem}: {axioms - ALLOWED}")
    print(f"{theorem}  {monotonic() - start:.2f} s  axioms {', '.join(sorted(axioms))}", flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--build", required=True, type=Path, help="existing build from OriginalEntries.py --build")
    parser.add_argument("--output", required=True, type=Path, help="directory for the two conditional Lean files")
    parser.add_argument("--check", action="store_true", help="run both standalone type and axiom checks")
    parser.add_argument("--memory", type=int, default=10500, help="single-Lean-process memory cap in MB")
    args = parser.parse_args()
    check_pins()
    build, output = args.build.resolve(), args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="mdo4-conditional-sections-") as temporary:
        directory = Path(temporary)
        ordinary = directory / "ordinary"
        ordinary.mkdir()
        for name in ("early.tsv", "old.tsv"):
            (ordinary / name).write_bytes(b"")
        discover_roots(build, directory, args.memory)
        audits = []
        for label, stem, name, target, parent in CASES:
            data = render(build, directory / (label + ".tsv"), ordinary, parent).encode("utf8")
            (output / (stem + ".lean")).write_bytes(data)
            headroom = 512 * 1024 - len(data)
            print(f"{stem}  {len(data):,} bytes  SHA-256 {sha256(data).hexdigest()}  {headroom:,} bytes of headroom",
                  flush=True)
            audits.append((data, directory / (stem + "Audit.lean"), name, target))
        if args.check:
            for data, audit, name, target in audits:
                verify_standalone(data, audit, name, target, args.memory)


if __name__ == "__main__":
    main()
