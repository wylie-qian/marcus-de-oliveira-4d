"""Render and optionally check the original two targets under the finite section budgets."""

from argparse import ArgumentParser
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from CompactSupportCover import SELECTED_ROWS, cover, lean_records
from OriginalEntries import TARGETS
from standalone.proof_syntax import standard
from standalone.source import selected_modules
from verify import ALLOWED, FC, HERE, check_pins


H2, PARENT = (target for _, target in TARGETS)
NAMESPACE = "OMA.MDO4.FiniteSectionBridge"
HYPOTHESES = """(closed : CompactSupportCover.ClosedRows)
    (full : ∀ j : Fin 103, BudgetSymmetry.BudgetOn (SectionSupportTable.activeSet (SixSectionData.axes j)))"""
RECTANGLE_HYPOTHESES = "(closed : ClosedOutsideRectangles) (full : RemainingFullRows)"
# Six free rectangle rows and fourteen other closed supports cover all 81 five-axis faces.
RECTANGLE_DONORS = (47, 49, 52, 53, 83, 91)
OTHER_DONORS = (3, 4, 8, 13, 22, 29, 35, 39, 51, 57, 78, 79, 86, 98)
RECTANGLE_FRONT = """def ClosedOutsideRectangles : Prop :=
  ∀ j ∈ CompactSupportCover.selectedRows, j ∉ ContactRectangleRows.cases →
    ∀ S ⊆ SectionSupportTable.activeSet (SixSectionData.axes j), BudgetSymmetry.BudgetOn S

def RemainingFullRows : Prop :=
  ∀ j : Fin 103, j ∉ ContactRectangleRows.cases → j ∉ CompactSupportCover.selectedRows →
    BudgetSymmetry.BudgetOn (SectionSupportTable.activeSet (SixSectionData.axes j))

"""
RECTANGLE_PROOF = """  apply CompactSupportCover.canonical_of_six
  · intro j selected S hs
    by_cases hr : j ∈ ContactRectangleRows.cases
    · exact ContactRectangleRows.budgetOn_subset j hr hs
    · exact closed j selected hr S hs
  · intro S hS
    obtain ⟨j,rfl⟩ := SixBudgetTable.row_of_residual S hS
    by_cases hr : j ∈ ContactRectangleRows.cases
    · exact ContactRectangleRows.budgetOn_subset j hr (Finset.Subset.refl _)
    · by_cases selected : j ∈ CompactSupportCover.selectedRows
      · exact closed j selected hr _ (Finset.Subset.refl _)
      · exact full j hr selected"""
CASES = (
    ("finite-h2", "ConditionalFiniteH2ReusedParameter", "originalH2", H2, False),
    ("finite-parent", "ConditionalFiniteParentReusedParameter", "parent", PARENT, True),
)


def discover_roots(build, directory, memory, rectangles=False):
    source = (HERE / "OriginalDependencies.lean").read_text(encoding="utf8")
    lo = source.index("  let mut requests")
    hi = source.index("  for (roots, label", lo)
    roots = """  let shared := [``OMA.MDO4.SevenContactTarget.remaining_H2_of_canonical_budget_support,
    ``OMA.MDO4.CurveContactGrowth.grow_below_seven, ``OMA.MDO4.CompactSupportCover.canonical_of_six,
    ``OMA.MDO4.SixBudgetTable.row_of_residual]
  let requests := [(shared,"finite-h2",false,fullDir),
    (shared ++ [``OMA.MDO4.four_of_remaining_H2],"finite-parent",true,fullDir)]
"""
    if rectangles:
        marker = "``OMA.MDO4.SixBudgetTable.row_of_residual"
        roots = replace_once(roots, marker, marker + ", ``OMA.MDO4.ContactRectangleRows.budgetOn_subset")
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


def use_rectangle_cover(source):
    donors = RECTANGLE_DONORS + OTHER_DONORS
    previous = lean_records(cover())
    witnesses = cover(donors)
    if {j for _, _, j in witnesses if j is not None} != set(donors):
        raise ValueError("Each selected closed row must supply a five-axis witness")
    def declaration(rows):
        return "def selectedRows : Finset (Fin 103) := {" + ",".join(map(str, sorted(rows))) + "}"
    source = replace_once(source, declaration(SELECTED_ROWS), declaration(donors))
    return replace_once(source, previous, lean_records(witnesses))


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


def render(build, inventory, ordinary, parent, rectangles=False):
    header, modules = selected_modules(build, inventory, ordinary, parent, include_solution=False)
    if rectangles:
        modules["CompactSupportCover"] = use_rectangle_cover(modules["CompactSupportCover"])
    hypotheses = RECTANGLE_HYPOTHESES if rectangles else HYPOTHESES
    front = RECTANGLE_FRONT if rectangles else ""
    proof = RECTANGLE_PROOF if rectangles else """  apply CompactSupportCover.canonical_of_six closed
  intro S hS
  obtain ⟨j,rfl⟩ := SixBudgetTable.row_of_residual S hS
  exact full j"""
    bridge = f"""namespace {NAMESPACE}

{front}theorem originalH2 {hypotheses} : {H2} := by
  apply SevenContactTarget.remaining_H2_of_canonical_budget_support CurveContactGrowth.grow_below_seven
{proof}

"""
    if parent:
        bridge += f"""theorem parent {hypotheses} : {PARENT} := four_of_remaining_H2 (originalH2 closed full)

"""
    return forward_curve_parameter(standard(header + "".join(modules.values()) + bridge + f"end {NAMESPACE}\n"))


def verify_standalone(data, audit, name, target, memory, rectangles=False):
    hypotheses = RECTANGLE_HYPOTHESES if rectangles else HYPOTHESES
    counts = ""
    if rectangles:
        counts = """example : (Finset.univ \\ ContactRectangleRows.cases).card = 88 := by decide +kernel
example : (CompactSupportCover.selectedRows \\ ContactRectangleRows.cases).card = 14 := by decide +kernel
example : (Finset.univ \\ (ContactRectangleRows.cases ∪ CompactSupportCover.selectedRows)).card = 74 := by decide +kernel
"""
    guard = f"""
namespace {NAMESPACE}
{counts}example {hypotheses} : _root_.{target} := {name} closed full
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
    parser.add_argument("--rectangles", action="store_true", help="discharge matching rectangles and their faces")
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
        discover_roots(build, directory, args.memory, args.rectangles)
        audits = []
        for label, stem, name, target, parent in CASES:
            if args.rectangles:
                stem = stem.replace("ReusedParameter", "WithRectangles")
            data = render(build, directory / (label + ".tsv"), ordinary, parent, args.rectangles).encode("utf8")
            (output / (stem + ".lean")).write_bytes(data)
            headroom = 512 * 1024 - len(data)
            print(f"{stem}  {len(data):,} bytes  SHA-256 {sha256(data).hexdigest()}  {headroom:,} bytes of headroom",
                  flush=True)
            audits.append((data, directory / (stem + "Audit.lean"), name, target))
        if args.check:
            for data, audit, name, target in audits:
                verify_standalone(data, audit, name, target, args.memory, args.rectangles)


if __name__ == "__main__":
    main()
