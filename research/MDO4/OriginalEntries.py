"""Check the two original solution names independently in the pinned OMA environment."""
from argparse import ArgumentParser
from collections import defaultdict
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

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


def check_entries(build, existing=False, inventory_dir=None):
    env = {**os.environ, "LEAN_PATH": str(build)}
    if inventory_dir is not None:
        env["MDO4_INVENTORY_DIR"] = str(inventory_dir)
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


def replay_manifest(build, parent_inventory):
    """Group the parent's reachable constants by the import order of the audited build."""
    wanted = defaultdict(set)
    for line in parent_inventory.read_text(encoding="utf8").splitlines():
        module, name, _ = line.split("\t")
        wanted[module].add(name)
    roots = {"OMA.MDO4.FourDimensional.remaining_H2", "OMA.MDO4.FourDimensional.four_dimensional"}
    if not roots <= wanted["MDO4.FourDimensional"]:
        raise ValueError("The parent inventory must include both original proof terms")
    child = "OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1"
    order = [child]
    for name in dependency_order(("FourDimensional",), source_directory=build / "MDO4"):
        module = "MDO4." + name
        if module in wanted:
            order.append(module)
    if set(order) != set(wanted):
        raise ValueError(f"Replay import order differs from the inventory: {set(order) ^ set(wanted)}")
    return "\n\n".join("\n".join([module, *sorted(wanted[module])]) for module in order)


def replay_entries(build):
    """Recheck all reachable project proof terms over the official parent reduction and Mathlib."""
    with tempfile.TemporaryDirectory(prefix="mdo4-kernel-replay-") as directory:
        staging = Path(directory)
        check_entries(build, existing=True, inventory_dir=staging)
        manifest = staging / "replay.txt"
        data = replay_manifest(build, staging / "parent.tsv").encode("utf8")
        manifest.write_bytes(data)
        print(f"Kernel replay manifest SHA-256 {sha256(data).hexdigest()}", flush=True)
        started = time.monotonic()
        subprocess.run(
            ["lake", "env", "lean", "--threads=1", "--memory=15000", "--run",
             str(HERE / "audit" / "ReplayOriginalTerms.lean"), str(manifest)],
            cwd=FC, env={**os.environ, "LEAN_PATH": str(build)}, check=True,
        )
        print(f"Fresh kernel replay passed in {time.monotonic() - started:.2f} seconds.", flush=True)


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    mode = args.add_mutually_exclusive_group()
    mode.add_argument("--checked-build", type=Path, help="audit an existing build with the renamed sibling")
    mode.add_argument("--replay-build", type=Path, help="audit an existing build and replay both proof terms in a fresh kernel")
    mode.add_argument("--build", type=Path, help="keep a fresh build and audit both entries")
    parsed = args.parse_args()
    check_pins()
    if parsed.replay_build:
        replay_entries(parsed.replay_build.resolve())
    elif parsed.checked_build:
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
