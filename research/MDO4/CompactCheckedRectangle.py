"""Retarget the rectangle proof's chambers in an independent Lean build."""

from argparse import ArgumentParser
import json
from pathlib import Path
import re

from CompactOrdinarySource import source_stages


MODULES = ("CompactChamberStraight", "CompactChamberFace", "CompactFiveReuse2", "RectangleRemainderSigns")
BATCH = re.compile(r"\bCompactChamber(Straight[0-3]|Face[0-5])\b")
ASSEMBLY = "CompactOrdinarySigns.assembly.OMA.MDO4."
GROUP_CASE = re.compile(rf"(?:{re.escape(ASSEMBLY)})?Compact(?:Chamber|Checked)(?:Straight[0-3]|Face[0-5])"
                        r"\.(?:Row\d+\.)?row(\d+)_pos\b")
DONOR_CASE = re.compile(r"Compact(?:Chamber|Checked)Straight[1-3]\.row(\d+)_pos_of_lower\b")


def use_checked_batch(text):
    return BATCH.sub(r"CompactChecked\1", text)


def transitions(pattern, text):
    result = []
    for match in pattern.finditer(text):
        replacement = use_checked_batch(match[0])
        result.append({"row": int(match[1]), "old": match[0], "new": replacement,
                       "export": replacement.removeprefix(ASSEMBLY)})
    return result


def overlay(source, destination):
    if source.resolve() == destination.resolve():
        raise ValueError("Choose a separate destination for the checked rectangle overlay")
    original = {name: (source / f"{name}.lean").read_text(encoding="utf8") for name in MODULES}
    leaves = transitions(GROUP_CASE, original["RectangleRemainderSigns"])
    donors = transitions(DONOR_CASE, original["CompactFiveReuse2"])
    if len(leaves) != 34 or {record["row"] for record in donors} != {43, 84, 91} or len(donors) != 3:
        raise ValueError("Expected the rectangle dispatcher and its three conditional straight donors")
    destination.mkdir(parents=True, exist_ok=True)
    for name, content in original.items():
        replaced = use_checked_batch(content)
        if replaced == content and "CompactChecked" not in content:
            raise ValueError(f"The source of {name} does not point to a checked chamber batch")
        path = destination / f"{name}.lean"
        if not path.is_file() or path.read_text(encoding="utf8") != replaced:
            path.write_text(replaced, encoding="utf8", newline="\n")
    return {"source_modules": list(MODULES), "rectangle_leaves": leaves, "five_axis_donors": donors}


def declaration_names(rows):
    return {row.split("\t")[1] for row in rows}


def export_stages(build, mapping, output):
    """Check the compiled destinations and prepare both declaration inventories for flattening."""
    targets = mapping["rectangle_leaves"] + mapping["five_axis_donors"]
    proof_names = {"OMA.MDO4." + record["new"] for record in targets}
    source_names = {"OMA.MDO4." + record["export"] for record in targets}
    proof_names.add("OMA.MDO4.ContactRectangleRows.budgetOn_subset")
    reference = build / "ordinary-footprint"
    for entry in ("remaining", "parent"):
        inventory = build / f"{entry}.tsv"
        live = declaration_names(inventory.read_text(encoding="utf8").splitlines())
        if missing := proof_names - live:
            raise ValueError(f"Missing checked destinations in the {entry} proof: {sorted(missing)}")
        if stale := {name for name in live if BATCH.search(name)}:
            raise ValueError(f"The {entry} proof still refers to earlier batches: {sorted(stale)}")
        early, late = source_stages(inventory, reference, (build / "MDO4", Path(__file__).parent))
        if missing := source_names - declaration_names(early + late):
            raise ValueError(f"Missing declarations in the {entry} source stages: {sorted(missing)}")
        directory = output / entry
        directory.mkdir(parents=True, exist_ok=True)
        for stage, rows in (("early", early), ("late", late)):
            (directory / f"{stage}.tsv").write_text("\n".join(rows) + "\n", encoding="utf8", newline="\n")
        print(f"{entry}: {len(early)} early and {len(late)} late source declarations")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="module sources of the rectangle build")
    parser.add_argument("destination", type=Path, help="module directory of an independent build")
    parser.add_argument("--map", type=Path, help="write the direct and pure-source theorem names")
    parser.add_argument("--export", type=Path, help="verify and split the compiled original entry inventories")
    args = parser.parse_args()
    result = overlay(args.source, args.destination)
    if args.map:
        args.map.write_text(json.dumps(result, indent=2) + "\n", encoding="utf8", newline="\n")
    if args.export:
        export_stages(args.destination.parent, result, args.export)
    print(f"Rewrote {len(MODULES)} modules for 34 chamber leaves and three conditional donors.")
