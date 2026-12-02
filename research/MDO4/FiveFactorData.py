"""Reconstruct the four remaining five-axis factor-deletion certificates."""

import argparse
from itertools import permutations
import json
from pathlib import Path
import re

from ContactBudgets import parse_factor
from HigherSectionData import lean_vector, section_rows
from HoldenFiveCycles import divide_exact
from IsoclinicGlobal import require


HERE = Path(__file__).resolve().parent
TARGETS = ((0, 1, 3, 6, 7), (0, 3, 5, 7, 10), (3, 4, 5, 6, 7), (3, 4, 5, 7, 8))


def physical_actions():
    source = (HERE / "ContactOrbitData.lean").read_text(encoding="utf8")
    section = source.split("def axisTable", 1)[1].split("\n\n", 1)[0]
    actions = [tuple(map(int, row.split(","))) for row in re.findall(r"!\[([\d ,]+)\]", section)]
    require(len(actions) == 24 and all(sorted(a) == list(range(13)) for a in actions),
            "The physical axis table must contain 24 permutations")
    return actions


def lower_witness(axes, factor, four, actions):
    for removed in range(5):
        if any(c < 0 and e[removed] for e, c in factor.items()):
            continue
        keep = tuple(k for k in range(5) if k != removed)
        kept_axes = tuple(axes[k] for k in keep)
        for r, action in enumerate(actions):
            for lower, (lower_axes, q) in enumerate(four):
                mapped = tuple(action[i] for i in lower_axes)
                if set(mapped) != set(kept_axes):
                    continue
                order = tuple(kept_axes.index(i) for i in mapped)
                selected = [keep[i] for i in order]
                restricted = {tuple(e[i] for i in selected): c for e,c in factor.items() if not e[removed]}
                quotient = divide_exact(dict(q), restricted)
                return removed, list(permutations(range(4))).index(order), r, lower, restricted, quotient
    raise ValueError(f"No positive lower factor for {axes}")


def term_list(poly):
    return "[" + ", ".join(f"⟨{c}, {lean_vector(e)}⟩" for e, c in sorted(poly.items())) + "]"


def render():
    actions = physical_actions()
    five = list(section_rows(5))
    four = list(section_rows(4))
    original = json.loads((HERE / "contact-factors.json").read_text(encoding="utf8"))
    all_factors, indices, witnesses, row_ids = [], [], [], []
    for row, axes in enumerate(TARGETS):
        j = next(i for i, (a, _) in enumerate(five) if a == axes)
        row_ids.append(j)
        quotient = dict(five[j][1])
        factors = []
        for item in original[",".join(map(str, axes))]:
            f = parse_factor(item, 5)
            quotient = divide_exact(quotient, f)
            factors.append(f)
        factors.append(quotient)
        ids = []
        for f in factors:
            index = len(all_factors)
            ids.append(index)
            all_factors.append(f)
            if min(f.values()) < 0:
                witnesses.append((row, index, *lower_witness(axes, f, four, actions)))
        indices.append(ids)
    lines = ["import MDO4.SectionPolynomial", "", "/-! Explicit factors and their four-axis divisors. -/",
             "namespace OMA.MDO4.FiveFactorData", "", "open SectionPolynomial (Term)", "",
             f"def rowIndex : Fin 4 → Fin 73 := {lean_vector(row_ids)}", ""]
    for j, f in enumerate(all_factors):
        lines.extend([f"private def termList{j} : List (Term 5) := {term_list(f)}", ""])
    count = len(all_factors)
    lines.extend([f"def factor : Fin {count} → List (Term 5) := ![" +
                  ", ".join(f"termList{i}" for i in range(count)) + "]", "",
                  f"def indices : Fin 4 → List (Fin {count}) := ![" +
                  ", ".join(str(ids) for ids in indices) + "]", "",
                  "def factors (j : Fin 4) : List (List (Term 5)) := (indices j).map factor", "",
                  "structure Witness where", "  row : Fin 4", f"  factorId : Fin {count}",
                  "  removed : Fin 5", "  order : Fin 24", "  stabilizer : Fin 24", "  lower : Fin 40",
                  "  divisor : List (Term 4)", "  quotient : List (Term 4)", ""])
    for j, (row, k, removed, order, r, lower, divisor, quo) in enumerate(witnesses):
        lines.extend([f"private def witness{j} : Witness :=",
                      f"  ⟨{row}, {k}, {removed}, {order}, {r}, {lower},",
                      f"   {term_list(divisor)},", f"   {term_list(quo)}⟩", ""])
    lines.extend([f"def witness : Fin {len(witnesses)} → Witness := ![" +
                  ", ".join(f"witness{i}" for i in range(len(witnesses))) + "]", "",
                  "end OMA.MDO4.FiveFactorData", ""])
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    args.destination.write_text(render(), encoding="utf8", newline="\n")
