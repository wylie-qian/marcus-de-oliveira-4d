"""Read the two source stages of the kernel-checked ordinary sign proof."""

from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent

RESTRICTED_SIGN = re.compile(r"\bFive(?:SignCases|ChamberOrder)\.evaluate_pos\s+(\d+)\s+"
                             r"\(by\s+decide(?:\s+\+kernel)?\)")
OLD_SIGN = re.compile(r"\bFive(?:CompleteSigns|SignCases|ChamberOrder)\.evaluate_pos\b")
ASSEMBLY_PREFIX = "OMA.MDO4.CompactOrdinarySigns.assembly."
ENTRY_MODULE = "MDO4.CompactOrdinarySigns"
SCRIPT_SUPPORT = {
    "MDO4.ThreeAxisBudget": ("vector_three_two",),
    "MDO4.CompactBudgetCosts": ("embedded_apply",),
    "MDO4.MixedCapHighGenerators": ("sixth",),
}

PUBLIC_ENTRY = """namespace OMA.MDO4.CompactOrdinarySigns

def cases : Finset (Fin 103) := CompactChamberSigns.cases

theorem evaluate_pos (j : Fin 103) (h : j ∈ cases) :
    SectionFactorBudget.PositiveOnBudget (SixSectionData.axes j) (SixSectionData.terms j) :=
  CompactChamberSigns.evaluate_pos j h

end OMA.MDO4.CompactOrdinarySigns
"""


def replace_sign_calls(text):
    """Change a late proof to call the compact full dispatcher."""
    text = RESTRICTED_SIGN.sub(r"CompactFiveSigns.evaluate_pos \1", text)
    text = text.replace("FiveCompleteSigns.evaluate_pos", "CompactFiveSigns.evaluate_pos")
    if match := OLD_SIGN.search(text):
        raise ValueError(f"Unrecognized restricted sign call: {match[0]}")
    return text


def source_path(module, source_dirs):
    rel = module.removeprefix("MDO4.").replace(".", "/") + ".lean"
    path = next((p / rel for p in source_dirs if (p / rel).is_file()), None)
    if path is None:
        raise FileNotFoundError(rel)
    return path


def script_support(rows, source_dirs):
    """Keep tactic arguments that disappear when Lean elaborates the proof."""
    modules = {line.split("\t", 1)[0] for line in rows}
    for module, labels in SCRIPT_SUPPORT.items():
        if module not in modules:
            continue
        source = source_path(module, source_dirs).read_text(encoding="utf8")
        for label in labels:
            match = re.search(rf"^(?:@\[[^\]\n]+\][ \t]+)*private theorem {label}\b.*?(?:\n\n|\Z)", source, re.M | re.S)
            if match is None:
                raise ValueError(f"Missing scripted proof support {label} in {module}")
            first = source.count("\n", 0, match.start()) + 1
            last = first + match[0].rstrip().count("\n")
            yield f"{module}\tOMA.{module}.{label}\t{first}-{last}"


def source_stages(root_inventory, reference_inventory, source_dirs=(HERE,)):
    """Rebase a whole-proof inventory and split it around the compact five-axis entry.

    The stages use the ordinary module/name/span row format. Apply
    `replace_sign_calls` to the late declarations. Emit `PUBLIC_ENTRY` at the
    usual import-order position of `ENTRY_MODULE` if the root uses that module.
    """
    old_rows = (reference_inventory / "old.tsv").read_text(encoding="utf8").splitlines()
    early_rows = (reference_inventory / "early.tsv").read_text(encoding="utf8").splitlines()
    originals = {line.split("\t")[1]: line for line in old_rows}
    early_names = {line.split("\t")[1] for line in early_rows}
    early, late = [], []
    for line in root_inventory.read_text(encoding="utf8").splitlines():
        module, name, _ = line.split("\t")
        if name.startswith(ASSEMBLY_PREFIX):
            name = name.removeprefix(ASSEMBLY_PREFIX)
            if name not in originals:
                raise ValueError(f"Missing original source declaration for {name}")
            line = originals[name]
        elif module == ENTRY_MODULE:
            continue
        (early if name in early_names else late).append(line)
    early.extend(script_support(early, source_dirs))
    late.extend(row for row in script_support(late, source_dirs) if row not in early)
    return list(dict.fromkeys(early)), list(dict.fromkeys(late))


def inventory(path):
    by_module = defaultdict(set)
    for line in path.read_text(encoding="utf8").splitlines():
        module, _, span = line.split("\t")
        if span:
            lo, hi = map(int, span.split("-"))
            by_module[module.removeprefix("MDO4.")].update(range(lo-1, hi))
    return by_module


def selected_lines(stage, source_dirs, *, late=False):
    for module, ids in sorted(stage.items()):
        path = source_path(module, source_dirs)
        base = path.read_text(encoding="utf8").splitlines(keepends=True)
        if max(ids) >= len(base):
            raise ValueError(f"Source file for {module} does not match its compiled ranges")
        lines = "".join(base[i] for i in sorted(ids))
        yield module, replace_sign_calls(lines) if late else lines


def measure(path, sources):
    old, early, late = (inventory(path / f"{name}.tsv") for name in ("old", "early", "late"))
    for module in early.keys() & late.keys():
        late[module].difference_update(early[module])
    late = {mod: ids for mod, ids in late.items() if ids}
    def size(part, **opts):
        return sum(len(body.encode()) for _, body in selected_lines(part, sources, **opts))
    before = size(old)
    base = size(early)
    tail = size(late, late=True)
    print(f"Original ordinary proof: {before} UTF-8 bytes")
    print(f"Compact ordinary proof: {base} early + {tail} late = {base+tail} UTF-8 bytes")
    print(f"Net decrease: {before-base-tail} UTF-8 bytes")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("inventory", type=Path)
    parser.add_argument("--sources", type=Path, action="append", default=[])
    parser.add_argument("--root-inventory", type=Path, help="inventory of a root using the ordinary signs")
    parser.add_argument("--stages", type=Path, help="output directory for the split root inventory")
    args = parser.parse_args()
    sources = [*args.sources, HERE]
    if bool(args.root_inventory) != bool(args.stages):
        parser.error("--root-inventory and --stages must be used together")
    if args.root_inventory:
        args.stages.mkdir(parents=True, exist_ok=True)
        for stage, rows in zip(("early", "late"), source_stages(args.root_inventory, args.inventory, sources)):
            (args.stages / f"{stage}.tsv").write_text("\n".join(rows) + "\n", encoding="utf8", newline="\n")
            print(f"{stage}: {len(rows)} declarations")
    else:
        measure(args.inventory, sources)
