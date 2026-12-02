"""Render nine six-axis proper-face certificates and twelve factored face deletions."""

import argparse
import json
from pathlib import Path

from ContactBudgets import parse_factor
from FiveFactorData import physical_actions
from FiveSubfaceData import HERE, face_data, generators, lower_tables, row_source
from HigherSectionData import lean_vector, six_axis_encoding_order
from HoldenFiveCycles import divide_exact
from IsoclinicGlobal import require


DELETIONS = (13, 20, 25, 47, 49, 51, 52, 66, 73, 74, 89, 92)
GROUPS = ("First", "Second", "Third", "Fourth", "Fifth", "Sixth")


def encode(poly):
    return [[int("".join(map(str, e))), c] for e, c in sorted(poly.items())]


def deletion_records(j, tables, actions, original, records):
    high, q = tables[6][j]
    encoded = original[",".join(map(str, high))]
    factors = [parse_factor(t, 6) for t in encoded]
    quotient = q
    for f in factors:
        quotient = divide_exact(quotient, f)
    target = []
    for f in [*factors, quotient]:
        multipliers = []
        if min(f.values()) < 0:
            for k in range(6):
                if any(e[k] and c < 0 for e, c in f.items()):
                    continue
                small = high[:k] + high[k+1:]
                low = {e[:k] + e[k+1:]: c for e, c in f.items() if not e[k]}
                try:
                    face_data(high, small, low, tables, actions)
                except ValueError as exc:
                    if "Missing face" in str(exc):
                        continue
                    raise
                multipliers.append((len(records), 0, 1, 1))
                records.append(("factor", small, encode(low)))
                break
            require(multipliers, "A signed factor needs a certified proper face")
        target.append((encode(f), 1, multipliers))
    return high, target


def render():
    source = json.loads((HERE / "HoldenSubface.json").read_text(encoding="utf8"))
    original = json.loads((HERE / "contact-factors.json").read_text(encoding="utf8"))
    tables, actions = lower_tables(6), physical_actions()
    records = list(source["generators"])
    cases = [(tuple(a), fs) for a, fs in source["cases"] if len(a) == 6]
    cases.extend(deletion_records(j, tables, actions, original, records) for j in DELETIONS)
    gs = generators(records)
    rows = [row_source(i, a, fs, tables, actions, records, gs) for i, (a, fs) in enumerate(cases)]
    require(len({j for j, _ in rows}) == 21, "Distinct six-axis certificates")
    for (j, _), (a, _) in zip(rows, cases):
        expected, terms = tables[6][j]
        actual, _ = six_axis_encoding_order(expected, list(terms.items()))
        require(actual == a, "Certificate order must match the checked six-axis table")
    sources = {}
    for part, group in enumerate(GROUPS):
        name = f"SixFace{group}"
        lines = ["import MDO4.FiveSignCases", "import MDO4.SixSectionData", "",
                 "/-! Strict signs from proper faces on the six-axis table. -/",
                 f"namespace OMA.MDO4.{name}", "", "open SectionPolynomial (Term)",
                 "open SectionFactorBudget (PositiveOnBudget)", "",
                 "set_option maxRecDepth 40000", "set_option maxHeartbeats 20000000", ""]
        for _, content in rows[4*part:4*(part+1)]:
            lines.extend(content)
        sources[name] = "\n".join([*lines, f"end OMA.MDO4.{name}", ""])
    indices = [j for j, _ in rows]
    lines = [f"import MDO4.SixFace{g}" for g in GROUPS]
    lines += ["", "/-! The twenty-one positive six-axis factorizations supported on proper faces. -/",
              "namespace OMA.MDO4.SixFaceBudget", "", "open SectionFactorBudget (PositiveOnBudget)",
              "", f"private def row : Fin 21 → Fin 103 := {lean_vector(indices)}", "",
              "def cases : Finset (Fin 103) := Finset.univ.image row", "",
              "theorem cases_card : cases.card = 21 := by decide +kernel", "",
              "theorem evaluate_pos (j : Fin 103) (hj : j ∈ cases) :",
              "    PositiveOnBudget (SixSectionData.axes j) (SixSectionData.terms j) := by",
              "  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj", "  fin_cases t"]
    lines += [f"  · exact SixFace{GROUPS[i//4]}.Row{i}.evaluate_pos" for i in range(21)]
    sources["SixFaceBudget"] = "\n".join([*lines,"","end OMA.MDO4.SixFaceBudget",""])
    return sources


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    for name, text in render().items():
        (args.destination / f"{name}.lean").write_text(text, encoding="utf8", newline="\n")
