"""Render the five-axis certificates using the fractional DFF budget."""

import argparse
import json
from pathlib import Path

from FiveChamberData import (
    HERE, LABELS, ZERO, coefficients, face_definitions, lean_terms, lean_vector,
    physical_actions, render_generator, section_tables,
)
from FiveChamberOrder import branch_indices, prerequisites
from HoldenChambers import chamber_generators, change_coordinates, polynomial
from HoldenFiveCycles import multiply
from IsoclinicGlobal import require


ROW = 37
AXES = (0, 3, 4, 9, 10)
SCALAR_KINDS = {"merged_DCF", "fractional_DFF", "shifted_CCF"}
GROUPS = {(3,): 0, (4,): 1, (3, 4): 2}


def scalar_generator(i, kind, args):
    if kind == "merged_DCF":
        a, singletons, d = args
        require((a, d) == (0, 9), "The merged cost uses the first principal and crossed pair")
        group = GROUPS[tuple(singletons)]
        output = f"FiveChamberCosts.joint (x 0) (FiveFractionalBudget.singletonTotal {group} (x 1) (x 2)) (x 3)"
        proof = f"FiveFractionalBudget.merged_nonneg U {group} (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)"
    elif kind == "fractional_DFF":
        branch, a, singletons, d, e, n, k = args
        require((a, d, e) == (0, 9, 10) and branch in ("cost", "spectral"), "Unexpected fractional cost axes")
        group = GROUPS[tuple(singletons)]
        spectral = str(branch == "spectral").lower()
        output = (f"FiveFractionalBudget.fractional {spectral} (x 0)\n"
                  f"      (FiveFractionalBudget.singletonTotal {group} (x 1) (x 2)) (x 3) (x 4) {n} {k}")
        proof = (f"FiveFractionalBudget.fractional_nonneg U {group} {spectral} (n := {n}) (k := {k}) "
                 "(by norm_num) (by norm_num) (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (scalar_budget U x hc)")
    else:
        a, b, c, d = args
        require(a == 0 and {b, c} == {3, 4} and d == 9, "The shifted CCF axes have changed")
        output = f"FiveChamberCosts.crossed (x 3) (x {AXES.index(b)}) (x {AXES.index(c)}+x 0)"
        proof = ("(FiveFractionalBudget.shifted_pos U (hx 0) (hx 1) (hx 2) (hx 3) (hx 4)"
                 " (scalar_budget U x hc))." + ("1" if b == 3 else "2"))
    definition = [
        "set_option maxRecDepth 20000 in", "set_option maxHeartbeats 8000000 in",
        f"private theorem scalar{i}_value (x : Fin 5 → ℝ) :",
        f"    value x table{i} = {output} := by",
        "  conv_lhs =>", "    arg 2", "    cbv",
        "  norm_num [value, Fin.prod_univ_five, powers_at_literal, FiveChamberCosts.crossed,",
        "    FiveChamberCosts.joint, FiveFractionalBudget.fractional,",
        "    FiveFractionalBudget.cleared, Matrix.cons_val_zero', Matrix.cons_val_succ']",
        "  ring", "",
    ]
    proof = f"by rw [scalar{i}_value]; exact {proof}"
    return definition, proof


def factor_rows(axes, q, factors, combinations, operation, generator, refs):
    tables, degree, identity = [], 0, {ZERO: 1}

    def image(i):
        p, strict, independent = generator(i)
        return change_coordinates(p, axes, operation), strict, independent

    for (entries, multiplicity), combination in zip(factors, combinations, strict=True):
        factor = polynomial(entries, 5)
        changed = change_coordinates(factor, axes, operation)
        multiplier, remainder, weighted, bound = coefficients(changed, combination, image)
        degree = max(degree, bound)
        terms = [f"⟨⟨{c}, {lean_vector(e)}⟩, {refs.index(i)}⟩" for e,c,i in weighted]
        entry = (f"  ⟨{lean_terms(factor)},\n   {lean_terms(multiplier)},\n   "
                 f"{lean_terms(remainder)},\n   [" + ",\n    ".join(terms) + "]⟩")
        for _ in range(multiplicity):
            tables.append(entry)
            identity = multiply(identity, factor)
    require(identity == q, "The fractional chamber factors must recover the original section")
    return tables, degree


def render():
    tables = {s: section_tables(s) for s in (3, 4, 5)}
    actions = physical_actions()
    axes, q = tables[5][ROW]
    require(axes == AXES, "The ordered five-axis row has changed")
    source = json.loads((HERE / "HoldenChambers.json").read_text(encoding="utf8"))
    records = source["generators"]
    _, factors, branches = next(c for c in source["cases"] if tuple(c[0]) == axes)
    require([op for op,_ in branches] == [["upper", 0, 1], ["lower", 0, 1]], "Unexpected threshold charts")
    cost_orbits = {name: {tuple(a[i] for i in labels) for a in actions} for name, labels in LABELS.items()}
    closure = prerequisites(records, {i for _, cs in branches for i in branch_indices(cs)})
    sliced = {i: (tuple(records[i][1]), polynomial(records[i][2], len(records[i][1])))
              for i in closure if records[i][0] == "factor"}
    faces, face_lines = face_definitions(closure, records, tables, actions)
    branch_data = []
    original, signs = {}, {}
    for operation, cert in branches:
        refs = branch_indices(cert)
        indices = prerequisites(records, refs)
        generator = chamber_generators(records, sliced, axes, operation, cost_orbits, lambda _face: True)
        entries, degree = factor_rows(axes, q, factors, cert, operation, generator, refs)
        for i in indices:
            p, strict, _ = generator(i)
            require(i not in original or p == original[i], "A generator changed on the original coordinates")
            original[i], signs[i] = p, strict
        branch_data.append((refs, indices, entries, degree))
    lines = [
        "import MDO4.FiveChamberUnitInterval", "import MDO4.FiveFractionalBudget",
        "import MDO4.FiveSectionData", "import MDO4.NineMaximizers", "",
        "/-! Fractional five-axis certificates rendered by `FiveChamberFractional.py`. -/", "",
        "namespace OMA.MDO4.FiveChamberFractional", "",
        "open scoped BigOperators Matrix", "open SectionPolynomial (Term value polynomial)",
        "open SectionExpression (Expr)", "open FiveChamberCertificate (Certificate constant constant_value)",
        "open FiveChamberGenerators", "open FiveChamberCoordinates", "open FiveChamberUnitInterval",
        "open SpectralOrbit (Unitary4)", "open BlockGapCoordinates (ordinaryCost expectation exceptional)",
        "open FiveSectionData (axes terms)", "open SectionEmbedding (liftTable)",
        "open SectionFactorBudget (PositiveOnBudget)", "", *face_lines,
        "private theorem powers_at_literal (a b c d e : ℕ) :",
        "    let p : Fin 5 → ℕ :=",
        "      Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons e (Fin.elim0 : Fin 0 → ℕ)))))",
        "    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d ∧ p 4 = e := ⟨rfl,rfl,rfl,rfl,rfl⟩", "",
        "private theorem axes_row : ∀ i : Fin 5, axes 37 i = (![0,3,4,9,10] : Fin 5 → Fin 13) i := by",
        "  decide +kernel", "",
        "private theorem scalar_budget (U : Unitary4) (x : Fin 5 → ℝ)",
        "    (h : (∑ i, x i*ordinaryCost (weight U) (axes 37 i)) < -expectation (weight U) exceptional) :",
        "    x 0*ordinaryCost (weight U) 0+x 1*ordinaryCost (weight U) 3+",
        "      x 2*ordinaryCost (weight U) 4+x 3*ordinaryCost (weight U) 9+",
        "      x 4*ordinaryCost (weight U) 10 < -expectation (weight U) exceptional := by",
        "  simp only [Fin.sum_univ_five, axes_row] at h",
        "  exact h", "",
    ]
    proof_map = {}
    references = {i for refs, _, _, _ in branch_data for i in refs}
    for i in closure:
        kind, *args = records[i]
        if i in references or kind in SCALAR_KINDS:
            lines.extend([f"private def table{i} : List (Term 5) := {lean_terms(original[i])}", ""])
        if kind in SCALAR_KINDS:
            definitions, proof = scalar_generator(i, kind, args)
            lines.extend(definitions)
            proof_map[i] = proof
            expr = f".table table{i}"
        elif kind == "product":
            left, right = args
            expr = f".mul generator{left} generator{right}"
        elif kind == "shrink":
            child, mode, a, lower = args
            require((mode, a, lower) == ("lower", 0, 1), "The threshold shrink sets the principal coefficient to one")
            expr = f"replace 0 (constant 1) generator{child}"
        else:
            setup, expr, strict, proof = render_generator(ROW, i, axes, records[i], faces, actions)
            require(strict == signs[i], "Extra generator strictness changed")
            lines.extend(setup)
            proof_map[i] = proof
        lines.extend([f"private def generator{i} : Expr 5 := {expr}", ""])
        if i in references and kind not in SCALAR_KINDS:
            degree = max(map(max, original[i]), default=0) + (1 if kind == "shrink" else 0)
            lines.extend([
                f"private theorem generator{i}_value (x : Fin 5 → ℝ) :",
                f"    value x table{i} = generator{i}.value x :=",
                f"  SectionExpression.value_eq_of_check {degree} (.table table{i}) generator{i} (by decide +kernel) x", "",
            ])
    for branch, (refs, indices, entries, degree) in enumerate(branch_data):
        k = len(refs)
        relation = "x 0 < 1" if branch == 0 else "1 ≤ x 0"
        checker = "bounded_product_pos" if branch == 0 else "translated_product_pos"
        generators = f"tables{branch}" if branch == 0 else "(fun j => .table (tables1 j))"
        lines.extend([
            f"private def tables{branch} : Fin {k} → List (Term 5) := {lean_vector(f'table{i}' for i in refs)}",
            f"private def strict{branch} : Fin {k} → Bool := {lean_vector(str(signs[i]).lower() for i in refs)}",
            f"private def certificate{branch} : List (Certificate 5 {k}) := [",
            ",\n".join(entries) + "]", "",
            "set_option maxRecDepth 32000 in", "set_option maxHeartbeats 0 in",
            f"private theorem row_{branch} (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)",
            "    (hc : (∑ i, x i*ordinaryCost (weight U) (axes 37 i)) < -expectation (weight U) exceptional)",
            f"    (hbound : {relation}) : 0 < SectionBudget.evaluate x (polynomial (terms 37)) := by",
        ])
        for i in indices:
            kind, *args = records[i]
            op = "0 <" if signs[i] else "0 ≤"
            if kind in SCALAR_KINDS:
                lines.extend([f"  have h{i} : {op} value x table{i} := {proof_map[i]}"])
            elif kind == "product":
                left, right = args
                l = f"h{left}" + (".le" if signs[left] and not signs[i] else "")
                r = f"h{right}" + (".le" if signs[right] and not signs[i] else "")
                lemma = "mul_pos" if signs[i] else "mul_nonneg"
                lines.extend([f"  have h{i} : {op} generator{i}.value x := {lemma} {l} {r}"])
            elif kind == "shrink":
                child = args[0]
                body = proof_map[child].replace(" x hx hc", " y hy hcost")
                if records[child][0] in SCALAR_KINDS:
                    body = body.replace("scalar_budget U x hc", "scalar_budget U y hcost").replace("(hx ", "(hy ")
                lines.extend([
                    f"  have h{i} : {op} generator{i}.value x := by",
                    "    let y := Function.update x 0 1",
                    "    obtain ⟨hy,hcost⟩ := decrease_budget U (axes 37) 0 x hx zero_le_one hbound hc",
                    f"    rw [generator{i}, replace_value, constant_value, Int.cast_one]",
                ])
                if records[child][0] in SCALAR_KINDS:
                    lines.append(f"    change {op} value y table{child}")
                lines.append(f"    exact {body}")
            else:
                lines.extend([f"  have h{i} : {op} generator{i}.value x :=", f"    {proof_map[i]}"])
        lines.extend([f"  have hg (i : Fin {k}) : 0 ≤ value x (tables{branch} i) := by", "    fin_cases i"])
        for i in refs:
            proof = f"h{i}" + (".le" if signs[i] else "")
            if records[i][0] in SCALAR_KINDS:
                lines.append(f"    · exact {proof}")
            else:
                lines.extend([f"    · change 0 ≤ value x table{i}",
                              f"      rw [generator{i}_value]", f"      exact {proof}"])
        lines.extend([f"  have hs (i : Fin {k}) (hi : strict{branch} i = true) : 0 < value x (tables{branch} i) := by",
                      "    fin_cases i"])
        for i in refs:
            if not signs[i]:
                lines.extend(["    · change false = true at hi", "      cases hi"])
            elif records[i][0] in SCALAR_KINDS:
                lines.append(f"    · exact h{i}")
            else:
                lines.extend([f"    · change 0 < value x table{i}", f"      rw [generator{i}_value]", f"      exact h{i}"])
        lines.extend([
            "  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]",
            f"  exact {checker} 0 {degree} {generators} strict{branch} _ certificate{branch}",
            "    (by decide +kernel) (by decide +kernel) x hx hbound hg hs", "",
        ])
    lines.extend([
        "/-- Strict budget positivity for the five-axis fractional crossed-pair section. -/",
        "theorem evaluate_pos : PositiveOnBudget (axes 37) (terms 37) := by",
        "  intro U x hx hc",
        "  rcases lt_or_ge (x 0) 1 with h | h",
        "  · exact row_0 U x hx hc h", "  · exact row_1 U x hx hc h", "",
        "end OMA.MDO4.FiveChamberFractional", "",
    ])
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    args.destination.write_text(render(), encoding="utf8", newline="\n")
