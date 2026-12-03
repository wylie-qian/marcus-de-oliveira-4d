"""Assemble both local single-file candidates from a source-matched Lean build."""
from argparse import ArgumentParser
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

from OriginalEntries import TARGETS, check_entries, source_for
from standalone.proof_syntax import standard
from standalone.source import PARENT, selected_modules
from standalone.tables import pack, principal_modules, section_tree_data
from verify import ALLOWED, FC, HERE, check_pins, dependency_order


def read_inventory(build, root, ordinary):
    for module in dependency_order(("FourDimensional",)):
        source = build/"MDO4"/(module+".lean")
        if not source.is_file() or source.read_text(encoding="utf8") != source_for(module):
            raise ValueError(f"Build source differs for MDO4.{module}")
        if not source.with_suffix(".olean").is_file():
            raise ValueError(f"Missing compiled module MDO4.{module}")
    os.environ["MDO4_INVENTORY_DIR"] = str(root)
    check_entries(build, existing=True)
    if ordinary is not None:
        env = {**os.environ, "LEAN_PATH": str(build), "MDO4_COMPACT_ORDINARY_INVENTORY": str(ordinary)}
        subprocess.run(["lake","env","lean",f"--root={HERE}",str(HERE/"CompactOrdinaryAudit.lean")],
                       cwd=FC,env=env,check=True)


def assemble(build, inventory, ordinary, output, tree=True):
    principals = principal_modules()
    tree_data = section_tree_data() if tree else None
    for mode, filename in (("remaining",PARENT+".R1.H2.lean"), ("parent",PARENT+".lean")):
        header, modules = selected_modules(build,inventory/(mode+".tsv"),ordinary,mode=="parent")
        pack(modules,principals,tree_data)
        contents = standard(header+"".join(modules.values())).encode("utf8")
        path = output/filename
        path.write_bytes(contents)
        print(f"{filename}  {len(contents):,} bytes  SHA-256 {sha256(contents).hexdigest()}",flush=True)


def assemble_conditional(build, inventory, output):
    """Render and audit implications with an explicit mathematical hypothesis."""
    ordinary = inventory / "no-ordinary-signs"
    ordinary.mkdir()
    for file in ("old.tsv","early.tsv"):
        (ordinary / file).write_text("",encoding="utf8")
    namespace = "OMA.MDO4.ConditionalCanonicalBudget"
    budget = "SevenContactTarget.CanonicalBudgetSupport"
    h2, parent_type = (target for _,target in TARGETS)
    env = os.environ.copy()
    env.pop("LEAN_PATH",None)
    for mode,parent in (("remaining",False),("parent",True)):
        header,modules = selected_modules(build,inventory/f"conditional-{mode}.tsv",ordinary,parent,
                                          include_solution=False)
        body = (f"namespace {namespace}\n\n"
                "/-- The original remaining statement conditional on the canonical unitary budget. -/\n"
                f"theorem originalH2 (uniform : {budget}) : {h2} :=\n"
                "  SevenContactTarget.remaining_H2_of_canonical_budget_support "
                "CurveContactGrowth.grow_below_seven uniform\n\n")
        claims = [("originalH2",h2)]
        if parent:
            body += ("/-- The original four-dimensional statement under the same budget hypothesis. -/\n"
                     f"theorem originalH1 (uniform : {budget}) : {parent_type} :=\n"
                     "  four_of_remaining_H2 (originalH2 uniform)\n\n")
            claims.append(("originalH1",parent_type))
        source = standard(header+"".join(modules.values())+body+f"end {namespace}\n")
        filename = "ConditionalBudgetParent.lean" if parent else "ConditionalBudgetH2.lean"
        data = source.encode("utf8")
        (output/filename).write_bytes(data)
        print(f"{filename}  {len(data):,} bytes  SHA-256 {sha256(data).hexdigest()}",flush=True)
        probe = inventory/filename
        audit = f"\n#print OMA.MDO4.{budget}\n"
        for name,target in claims:
            audit += f"#check ({namespace}.{name} : OMA.MDO4.{budget} → {target})\n"
            audit += f"#print axioms {namespace}.{name}\n"
        probe.write_bytes((source+audit).encode("utf8"))
        started = time.monotonic()
        run = subprocess.run(["lake","env","lean","--threads=1","--memory=6000",f"--root={inventory}",str(probe)],
                             cwd=FC,env=env,text=True,encoding="utf8",stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if run.returncode:
            raise ValueError(run.stdout)
        for name,_ in claims:
            declaration = namespace+"."+name
            reports = re.findall(r"'"+re.escape(declaration)+r"' depends on axioms:\s*\[([^\]]+)\]",run.stdout)
            if len(reports) != 1:
                raise ValueError(run.stdout)
            axioms = {s.strip() for s in reports[0].split(",")}
            if not axioms <= ALLOWED:
                raise ValueError(f"Unexpected axioms for {declaration}: {axioms-ALLOWED}")
            print(declaration,sorted(axioms),flush=True)
        print(f"Conditional {mode} audit passed in {time.monotonic()-started:.2f} seconds.",flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("build",type=Path,help="persistent build produced by OriginalEntries.py --build")
    parser.add_argument("output",type=Path,help="directory for the two generated files")
    parser.add_argument("--conditional-budget",action="store_true",
                        help="render and independently audit the two implications with the canonical budget as a hypothesis")
    parsed = parser.parse_args()
    check_pins()
    build = parsed.build.resolve()
    output = parsed.output.resolve()
    output.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="mdo4-candidate-") as staging:
        root = Path(staging)
        ordinary = root / "ordinary"
        if parsed.conditional_budget:
            os.environ["MDO4_CONDITIONAL_INVENTORY_DIR"] = str(root)
            read_inventory(build,root,None)
            assemble_conditional(build,root,output)
        else:
            read_inventory(build,root,ordinary)
            assemble(build,root,ordinary,output)
