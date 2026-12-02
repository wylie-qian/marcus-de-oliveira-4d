"""Check the two original solution names independently in the pinned OMA environment."""
from argparse import ArgumentParser
import os
from pathlib import Path
import re
import subprocess
import tempfile

from verify import ALLOWED, FC, H1, HERE, check_pins, dependency_order


PREFIX = "OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1"
TARGETS = (
    ("RemainingH2", PREFIX + "_H1_R1.H2"),
    ("FourDimensionalParent", PREFIX + ".H1"),
)
SIBLING = "OMA.MDO4.acceptedProjectionH1"


def source_for(module):
    source = H1 if module == "MergedH1" else HERE / (module + ".lean")
    body = source.read_text(encoding="utf8")
    uses = {"MergedH1": 1, "Closure": 2}
    if module in uses:
        if body.count("OMA.solution") != uses[module]:
            raise ValueError(f"Unexpected occurrences of the sibling proof name in {source}")
        body = body.replace("OMA.solution", SIBLING)
    return body


def compile_dependencies(build, env):
    package = build / "MDO4"
    package.mkdir()
    for module in dependency_order(("FourDimensional",)):
        source = package / (module + ".lean")
        source.write_text(source_for(module), encoding="utf8", newline="\n")
        print("Lean", module, flush=True)
        subprocess.run(
            ["lake", "env", "lean", f"--root={build}", "-o", str(source.with_suffix(".olean")), str(source)],
            cwd=FC, env=env, check=True,
        )


def check_entries(build, existing=False):
    env = {**os.environ, "LEAN_PATH": str(build)}
    if not existing:
        compile_dependencies(build, env)
    for name, target in TARGETS:
        entry = (HERE / "entries" / (name + ".lean")).read_text(encoding="utf8")
        if entry.count(f"theorem OMA.solution : {target} :=") != 1:
            raise ValueError(f"Original entry type differs from {target}")
        source = build / ("AuditEntry" + name + ".lean")
        guard = f"example : _root_.{target} := _root_.OMA.solution"
        source.write_text(f"{entry}\n{guard}\n#print axioms OMA.solution\n", encoding="utf8", newline="\n")
        run = subprocess.run(
            ["lake", "env", "lean", f"--root={build}", str(source)], cwd=FC, env=env,
            encoding="utf8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        (build / (name + "-axioms.log")).write_text(run.stdout, encoding="utf8", newline="\n")
        reports = re.findall(r"'OMA\.solution' depends on axioms:\s*\[([^\]]+)\]", run.stdout)
        pure = "'OMA.solution' does not depend on any axioms" in run.stdout
        if run.returncode or len(reports) + int(pure) != 1:
            raise ValueError(run.stdout)
        axioms = {s.strip() for s in reports[0].split(",")} if reports else set()
        if not axioms <= ALLOWED:
            raise ValueError(f"Unexpected axioms for {name}: {axioms - ALLOWED}")
        print(name, target, sorted(axioms), flush=True)
    graph = HERE / "OriginalDependencies.lean"
    subprocess.run(["lake", "env", "lean", f"--root={HERE}", str(graph)],
                   cwd=FC, env=env, check=True)


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    mode = args.add_mutually_exclusive_group()
    mode.add_argument("--checked-build", type=Path, help="audit an existing build with the renamed sibling")
    mode.add_argument("--build", type=Path, help="keep a fresh build and audit both entries")
    parsed = args.parse_args()
    check_pins()
    if parsed.checked_build:
        check_entries(parsed.checked_build.resolve(), existing=True)
    elif parsed.build:
        build = parsed.build.resolve()
        build.mkdir(parents=True, exist_ok=True)
        if any(build.iterdir()):
            args.error("--build needs an empty output directory")
        check_entries(build)
    else:
        with tempfile.TemporaryDirectory(prefix="mdo4-original-entries-") as directory:
            check_entries(Path(directory))
