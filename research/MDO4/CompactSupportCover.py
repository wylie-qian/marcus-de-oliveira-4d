"""Check the five-axis cover used by CompactSupportCover.lean."""

from itertools import combinations
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent
SELECTED_ROWS = (3, 4, 7, 11, 20, 22, 26, 43, 45, 49, 57, 61, 62, 71, 80, 81, 90, 98)


def require(test, reason):
    if not test:
        raise ValueError(reason)


def lean_vectors(filename, start, end, width):
    source = (ROOT / filename).read_text(encoding="utf-8")
    fragment = source.split(start, 1)[1].split(end, 1)[0]
    rows = [tuple(map(int, re.findall(r"\d+", body)))
            for body in re.findall(r"!\[([\d, ]+)\]", fragment)]
    return [row for row in rows if len(row) == width]


def move(axes, action):
    return tuple(sorted(action[i] for i in axes))


def data():
    actions = lean_vectors("ContactOrbitData.lean", "def axisTable", "set_option", 13)
    sections = lean_vectors("SixSectionData.lean", "private def axisOrder", "private theorem", 6)
    cycles = (ROOT / "BudgetFiveCycles.lean").read_text(encoding="utf-8").split("def axes", 1)[1]
    cycle_support = tuple(map(int, re.findall(r"\d+", cycles.split("{", 1)[1].split("}", 1)[0])))
    require(len(actions) == len(set(actions)) == 24, "Expected the 24 distinct stabilizer actions")
    require(all(sorted(action) == list(range(13)) for action in actions), "Expected permutations")
    require(len(sections) == 103 and all(len(set(row)) == 6 for row in sections), "Expected 103 six-axis rows")
    return actions, sections, cycle_support


def canonical(axes, actions):
    return min(move(axes, action) for action in actions)


def cover(selected_rows=SELECTED_ROWS):
    actions, sections, cycle_support = data()
    representatives = sorted({canonical(axes, actions) for axes in combinations(range(13), 5)})
    cycle_set = set(cycle_support)
    selected_sets = {i: set(sections[i]) for i in selected_rows}
    require(len(representatives) == 81, "Expected 81 five-axis representatives")
    records = []
    for axes in representatives:
        images = tuple(set(move(axes, action)) for action in actions)
        witness = next(((None, r) for r, image in enumerate(images) if image <= cycle_set), None)
        if witness is None:
            witness = next(((i, r) for i, row in selected_sets.items()
                            for r, image in enumerate(images) if image <= row), None)
        require(witness is not None, f"Uncovered five-axis representative {axes}")
        i, r = witness
        records.append((axes, r, i))
    return records


def lean_records(records):
    def row(record):
        axes, r, i = record
        section = f"some {i}" if i is not None else "none"
        return "⟨{" + ",".join(map(str, axes)) + f"}}, {r}, {section}⟩"

    return "  ![" + ",\n    ".join(map(row, records)) + "]"


def verify():
    source = (ROOT / "CompactSupportCover.lean").read_text(encoding="utf-8")
    rows = source.split("def selectedRows", 1)[1].split("{", 1)[1].split("}", 1)[0]
    require(tuple(map(int, re.findall(r"\d+", rows))) == SELECTED_ROWS, "Lean uses different six-axis rows")
    records = cover()
    require(lean_records(records) in source, "Lean uses different cover witnesses")
    _, _, cycle_support = data()
    require(sum(i is None for _, _, i in records) == 8, "Expected eight representatives in the five-cycle orbit")
    require({i for _, _, i in records if i is not None} == set(SELECTED_ROWS), "A selected row has no witness")
    print(f"Covered {len(records)} five-axis representatives with {len(SELECTED_ROWS)} six-axis rows "
          f"and the orbit of {cycle_support}.")


if __name__ == "__main__":
    verify()
