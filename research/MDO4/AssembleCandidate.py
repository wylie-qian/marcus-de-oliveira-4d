"""Assemble both local single-file candidates from a source-matched Lean build."""
from argparse import ArgumentParser
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tempfile

from OriginalEntries import check_entries, source_for
from standalone.proof_syntax import standard
from standalone.source import PARENT, selected_modules
from standalone.tables import pack, principal_modules, section_tree_data
from verify import FC, HERE, check_pins, dependency_order


def read_inventory(build, root, ordinary):
    for module in dependency_order(("FourDimensional",)):
        source = build/"MDO4"/(module+".lean")
        if not source.is_file() or source.read_text(encoding="utf8") != source_for(module):
            raise ValueError(f"Build source differs for MDO4.{module}")
        if not source.with_suffix(".olean").is_file():
            raise ValueError(f"Missing compiled module MDO4.{module}")
    os.environ["MDO4_INVENTORY_DIR"] = str(root)
    check_entries(build, existing=True)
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


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("build",type=Path,help="persistent build produced by OriginalEntries.py --build")
    parser.add_argument("output",type=Path,help="directory for the two generated files")
    parsed = parser.parse_args()
    check_pins()
    build = parsed.build.resolve()
    output = parsed.output.resolve()
    output.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="mdo4-candidate-") as staging:
        root = Path(staging)
        ordinary = root / "ordinary"
        read_inventory(build,root,ordinary)
        assemble(build,root,ordinary,output)
