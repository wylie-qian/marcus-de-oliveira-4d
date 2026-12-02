"""Rebuild the 27 compact charts for row 5 and audit their exact original statements."""
from argparse import ArgumentParser
import json
from pathlib import Path
import re
import tempfile

from CheckPrincipalSigns import run
from CompactSharedCharts import render, section_source
from IsoclinicGlobal import require
from SharedSingletonData import BRANCHES, HERE, ORDERS, SHAPES
from verify import ALLOWED, check_pins


def audit(build, deps, modules, row, tags):
    names = [*(f"OMA.MDO4.CompactShared{i:02d}.signs" for i in range(27)),
             "OMA.MDO4.CompactSharedSection.evaluate_pos", "OMA.MDO4.CompactSharedSection.budgetOn"]
    body = [*(f"import {m}" for m in [*modules, row]), "", "/-! Check all original chart and budget statements. -/",
            "open OMA.MDO4", ""]
    for name, tag in zip(names, tags):
        body += [f"example : SharedSingletonChart.Signs {tag} := {name}"]
    body += ["example (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i)",
             "    (hc : SharedSingletonBudget.Budget U x) :",
             "    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (SixSectionData.terms 5)) :=",
             "  CompactSharedSection.evaluate_pos U x hx hc",
             "example : BudgetSymmetry.BudgetOn (SectionSupportTable.activeSet (SixSectionData.axes 5)) :=",
             "  CompactSharedSection.budgetOn",
             *(f"#print axioms {name}" for name in names), ""]
    path = build/"SharedChartAudit.lean"
    path.write_text("\n".join(body), encoding="utf8", newline="\n")
    log = run(build, deps, path, False)
    records = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
    require(len(records) == len(names) and {a for a, b in records} == set(names), "Incomplete public audit")
    used = {ax.strip() for _, axioms in records for ax in axioms.split(",")}
    require(used <= ALLOWED, f"Unexpected axioms {used-ALLOWED}")
    print(f"Checked 27 original chart types, the strict row-5 sign and its budget with axioms {sorted(used)}.")


def verify(deps, existing=None):
    with tempfile.TemporaryDirectory(prefix="mdo4-chart-replay-") as directory:
        build = Path(directory)
        inputs = build/"inputs"
        render(inputs)
        names = ["CompactSharedCharts", "CompactSharedFactors", *(f"CompactShared{i:02d}" for i in range(27))]
        sources = {name: (inputs if name != names[0] else HERE)/(name+".lean") for name in names}
        groups = {name: "SharedChartProof"+str(i) for i, name in enumerate(names)}
        row = section_source()
        source = build/"SharedChartRow.lean"
        if existing is None:
            for name in names:
                body = sources[name].read_text(encoding="utf8")
                for dependency in names[:2]:
                    body = body.replace("import MDO4."+dependency+"\n", "import "+groups[dependency]+"\n")
                p = build/(groups[name]+".lean")
                p.write_text(body, encoding="utf8", newline="\n")
                run(build, deps, p)
                print("Lean", name, flush=True)
            for name in names[2:]:
                row = row.replace("import MDO4."+name+"\n", "import "+groups[name]+"\n")
            modules = [groups[name] for name in names[2:]]
        else:
            for name in names:
                p = existing/"MDO4"/(name+".lean")
                require(p.read_text(encoding="utf8") == sources[name].read_text(encoding="utf8") and
                        p.with_suffix(".olean").is_file(), f"Existing chart object has no matching source: {name}")
            deps = existing
            modules = ["MDO4."+name for name in names[2:]]
        source.write_text(row, encoding="utf8", newline="\n")
        run(build, deps, source)
        charts = json.loads((HERE/"shared-singleton-maps.json").read_text(encoding="utf8"))["charts"]
        tags = [f".{ORDERS[tuple(order)]} .{SHAPES[shape]} .{BRANCHES[branch]}" for order,shape,branch,_ in charts]
        audit(build, deps, modules, "SharedChartRow", tags)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("dependencies", type=Path, help="fixed Lean module root containing the original MDO4 proof")
    parser.add_argument("--checked-build", type=Path, help="check matching generated modules in this compiled tree")
    args = parser.parse_args()
    check_pins()
    verify(args.dependencies.resolve(), args.checked_build.resolve() if args.checked_build else None)
