"""Render the six-axis cone certificate using the canonical CFF bound."""

import argparse
import json
from pathlib import Path

from FiveChamberData import HERE, lean_terms, lean_vector, lower_witness
from HoldenChambers import chamber_generators, polynomial
from HoldenSubface import exponents
from IsoclinicGlobal import require
from SixChamberData import (
    cone_data, finish_row, generator_setup, header, load_inputs, prerequisites, references, render_faces, row_header,
)
from SixChamberProjected import merged_setup


ROW = 54
AXES = (0, 3, 4, 5, 8, 9)
SOURCE = "SixChamberCrossed.py"


def crossed_setup(i, args, table, actions):
    mode, center, first, second, donor = args
    require(mode in ("cost", "spectral"), "Invalid CFF polynomial")
    spectral = str(mode == "spectral").lower()
    canonical = (3, 9, 11) if donor is None else (0, 3, 9, 11)
    physical = (center, first, second) if donor is None else (donor, center, first, second)
    r = next(r for r, p in enumerate(actions) if tuple(p[k] for k in canonical) == physical)
    order = lean_vector(AXES.index(a) for a in physical)
    name = f"cffMap{i}"
    formula = f"SixDisjointCosts.shiftedFactor {spectral} (x {AXES.index(center)}) (x {AXES.index(first)})"
    last = f"x {AXES.index(second)}"
    if donor is not None:
        last += f"+x {AXES.index(donor)}"
    theorem = "cff_pos" if donor is None else "shifted_pos"
    lines = [
        f"private def {name} : Fin {len(canonical)} ↪ Fin 6 := ⟨{order}, by decide +kernel⟩", "",
        f"private def scalarTable{i} : List (Term 6) := {lean_terms(table)}", "",
        "set_option maxRecDepth 24000 in", "set_option maxHeartbeats 12000000 in",
        f"private theorem scalar{i}_value (x : Fin 6 → ℝ) :",
        f"    value x scalarTable{i} = {formula} ({last}) := by",
        "  conv_lhs =>", "    arg 2", "    cbv",
        "  norm_num [value, Fin.prod_univ_six, powers_at_literal, SixDisjointCosts.shiftedFactor,",
        "    FiveChamberCosts.crossed, FiveFractionalBudget.spectralDff]",
        "  ring", "",
    ]
    proof = [
        f"    change 0 < value x scalarTable{i}",
        f"    rw [scalar{i}_value]",
        f"    exact SixCrossedCosts.{theorem} U {spectral} (axes 54) {r} {name} (by decide +kernel) x hx hc",
    ]
    return lines, f".table scalarTable{i}", True, proof


def render(module):
    tables, actions, _, _, costs = load_inputs()
    costs["CFF"] = {tuple(action[i] for i in (3, 9, 11)) for action in actions}
    axes, table = tables[6][ROW]
    require(axes == AXES, "The CFF support order changed")
    source = json.loads((HERE / "HoldenChambersCrossed.json").read_text(encoding="utf8"))
    records = source["generators"]
    [(support, factors, [(operation, combination)])] = source["cases"]
    require(tuple(support) == axes and operation is None, "Expected one original-coordinate certificate")
    ids = references(combination)
    indices = prerequisites(records, ids)
    faces, sliced = {}, {}
    for i in indices:
        kind, *data = records[i]
        if kind == "factor":
            support, entries = data
            divisor = polynomial(entries, len(support))
            faces[i] = (len(support), *lower_witness(support, divisor, tables, actions))
            sliced[i] = tuple(support), divisor
    if module == "SixChamberCrossedFaces":
        return render_faces(faces, module=module, source=SOURCE)
    g = chamber_generators(records, sliced, axes, None, costs, lambda _face: True)
    imports = ["SixCrossedCosts", "SixChamberCrossedFaces", "SixChamberStar", "SixSectionData"]
    lines = header(module, imports, "The original-coordinate six-axis CFF chamber.", source=SOURCE)
    lines.extend([
        "open scoped BigOperators Matrix", "open SectionPolynomial (Term value)",
        "open SectionExpression (Expr)", "open FiveChamberCertificate (Certificate)",
        "open SixChamberCrossedFaces SixChamberStar SixChamberMergedCosts FiveChamberGenerators",
        "open SpectralOrbit (Unitary4)", "open BlockGapCoordinates (ordinaryCost expectation exceptional)",
        "open SixSectionData (axes terms)", "open SectionEmbedding (liftTable)",
        "open SectionFactorBudget (PositiveOnBudget)", "",
        "private theorem powers_at_literal (a b c d e f : ℕ) :",
        "    let p : Fin 6 → ℕ := Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d",
        "      (Fin.cons e (Fin.cons f (Fin.elim0 : Fin 0 → ℕ))))))",
        "    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d ∧ p 4 = e ∧ p 5 = f := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩", "",
    ])
    strictness, bounds, proofs = {}, {}, {}
    for i in indices:
        kind, *args = records[i]
        if kind == "product":
            left, right = args
            expr = f".mul generator{left} generator{right}"
            strict = strictness[left] and strictness[right]
            bounds[i] = tuple(a+b for a,b in zip(bounds[left], bounds[right]))
            factor = "mul_pos" if strict else "mul_nonneg"
            lhs = f"h{left}" + (".le" if strictness[left] and not strict else "")
            rhs = f"h{right}" + (".le" if strictness[right] and not strict else "")
            definitions, proof = [], [f"    exact {factor} {lhs} {rhs}"]
        else:
            bounds[i] = tuple(max(e[k] for e in g(i)[0]) for k in range(6))
            if kind == "CFF":
                definitions, expr, strict, proof = crossed_setup(i, args, g(i)[0], actions)
            else:
                setup = (merged_setup(ROW, i, axes, kind, args) if kind in ("merged_DCF", "shifted_CCF") else
                         generator_setup(ROW, i, axes, records[i], faces, actions))
                definitions, expr, strict, pp = setup
                proof = ["    exact " + pp]
        require(strict == g(i)[1], "The generator strictness changed")
        lines.extend([*definitions, f"private def generator{i} : Expr 6 := {expr}", ""])
        proofs[i], strictness[i] = proof, strict
    rows, degree = cone_data(ROW, axes, table, axes, factors, combination, g, ids)
    for branch in combination:
        for i, code, _, _ in branch:
            if i >= 0:
                degree = max(degree, max(a+b for a,b in zip(exponents(code, 6), bounds[i])))
    signs = [strictness[i] for i in ids]
    lines.extend(row_header(ROW, ids, [f"generator{i}" for i in ids], signs, rows))
    for i in indices:
        op = "0 <" if strictness[i] else "0 ≤"
        lines.extend([f"  have h{i} : {op} generator{i}.value x := by", *proofs[i]])
    lines.extend(finish_row(ROW, ids, signs, degree))
    lines.extend([
        "/-- Strict positivity on the crossed-pair support at every genuine unitary budget. -/",
        "theorem evaluate_pos : PositiveOnBudget (axes 54) (terms 54) := row54_pos", "",
        f"end OMA.MDO4.{module}", "",
    ])
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", choices=["SixChamberCrossedFaces", "SixChamberCrossed"])
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    args.destination.write_text(render(args.module), encoding="utf8", newline="\n")
