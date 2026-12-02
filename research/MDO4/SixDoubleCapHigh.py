"""Render the integer high-region certificate for the two-DCF section."""

import argparse
import json
from collections import Counter, defaultdict
from itertools import combinations
from math import lcm, prod
from pathlib import Path

from FiveChamberData import HERE, lean_terms, lean_vector
from HoldenDoubleCap import A, T, C, F, G, H, ONE, DELTA, budget_polynomials, chart, check_cone, high_sources
from HoldenFiveCycles import add, multiply
from IsoclinicGlobal import require
from SixChamberData import header, load_inputs


FACTORS = (A, T, C, F, G, add(ONE,H), DELTA, add(DELTA,C))
NUMERATORS = [(0,), (1,), (7,), (3,), (4,), (7,)]
DENOMINATORS = [(), (6,), (1,6), (6,), (6,), (1,2,5)]
ENLARGED_NUMERATORS = [*NUMERATORS[:5], (6,7)]
ENLARGED_DENOMINATORS = [(), (), (1,), (), (), (1,2,5)]


def exponents(p, numerator, denominator):
    combined = Counter()
    for i, multiplicity in enumerate(p):
        for j in numerator[i]:
            combined[j] += multiplicity
        for j in denominator[i]:
            combined[j] -= multiplicity
    return tuple(combined[j] for j in range(len(FACTORS)))


def clearance(rows):
    return [max(0,-min(w[i] for w in rows.values())) for i in range(len(FACTORS))]


def expand(p, rows, clearing):
    out = Counter()
    mass = 0
    degrees = [0]*6
    factor_masses = [sum(map(abs, g.values())) for g in FACTORS]
    factor_degrees = [tuple(max(e[i] for e in g) for i in range(6)) for g in FACTORS]
    powers = [[ONE] for _ in FACTORS]
    for e, c in p.items():
        cleared = [a+b for a,b in zip(rows[e],clearing,strict=True)]
        require(min(cleared) >= 0, "A factor denominator remains")
        image = {next(iter(ONE)):c}
        for j, power in enumerate(cleared):
            while len(powers[j]) <= power:
                powers[j].append(multiply(powers[j][-1],FACTORS[j]))
            image = multiply(image,powers[j][power])
        out.update(image)
        mass += abs(c)*prod(s**k for s,k in zip(factor_masses,cleared,strict=True))
        for i in range(6):
            degrees[i] = max(degrees[i],sum(k*d[i] for k,d in zip(cleared,factor_degrees,strict=True)))
    return {e:c for e,c in out.items() if c}, mass, degrees


def original_chart(p):
    rows = {e:exponents(e,NUMERATORS,DENOMINATORS) for e in p}
    clearing = clearance(rows)
    # Match the principal compression used before the second substitution.
    clearing[6] = max(sum(e[1:]) for e in p)
    expanded, mass, degrees = expand(p,rows,clearing)
    powers = [ONE]
    for _ in range(clearing[6]):
        powers.append(multiply(powers[-1],DELTA))
    projected = add(*(multiply({e:c},powers[clearing[6]-sum(e[1:])]) for e,c in p.items()))
    require(expanded == chart(projected), "The two composed charts disagree")
    return expanded, clearing, mass, degrees


def cost_chart(p):
    rows = {e:exponents(e,ENLARGED_NUMERATORS,ENLARGED_DENOMINATORS) for e in p}
    d = clearance(rows)
    image, mass, degrees = expand(p, rows, d)
    require(image == chart(p), "A cost chart disagrees with its factor expansion")
    return d, mass, degrees


def render(part):
    tables = load_inputs()[0]
    _, target = tables[6][41]
    p, D, target_mass, target_degrees = original_chart(target)
    sources = high_sources()
    raw = json.loads((HERE / "double-dcf-cap.json").read_text(encoding="utf8"))["high"]
    scale = lcm(*(b for _, _, _, b in raw))
    rem = check_cone(p,sources,raw)
    anchor = (0,2,0,0,0,0)
    constant_weight = rem.pop(anchor)*scale
    require(constant_weight > 0 and constant_weight.denominator == 1, "The positive anchor is required")
    radix = 1+max(max(e) for _,e,_,_ in raw)

    def pack(p, c):
        return int(c)*radix**6+sum(k*radix**i for i,k in enumerate(p))

    weights = [(i, p, a*(scale//b)) for i,p,a,b in raw]
    grouped_weights = defaultdict(list)
    for i,p,c in weights:
        grouped_weights[i].append(pack(p,c))
    costs = budget_polynomials()
    exps, masses, degrees = zip(*(cost_chart(a) for a in costs),strict=True)
    masses = [*masses,*([4]*21)]
    degrees = [*degrees,*(tuple(2*int(i in pair) for i in range(6)) for pair in combinations(range(7),2))]
    width = (scale*target_mass+constant_weight.numerator+sum(c*masses[i] for i,_,c in weights)).bit_length()
    box = [max(target_degrees[k],anchor[k],*(p[k]+degrees[i][k] for i,p,_ in weights)) for k in range(6)]
    require(all(not D[i] for i in (0,3,4,7)) and all(not a[i] for i in (0,3,4,7) for a in exps),
            "The clearing factors must be strictly positive")
    names = [
        "open scoped BigOperators Matrix", "open SectionPolynomial (Term value)",
        "open SectionExpression (Expr)", "open DoubleDCFHighParameters (Parameters original enlarged retained)",
        "open FiveChamberCosts (joint crossed)", "open FiveFractionalBudget (spectralDff)",
        "open FiveChamberCertificate (constant coordinate sub sub_value constant_value coordinate_value)",
        "open FiveChamberCoordinates (power power_value)", "open LaurentSection (scalarProduct)",
        "open SixSectionData (axes terms)", "",
        "set_option maxRecDepth 52000", "set_option maxHeartbeats 0", "",
    ]
    if part == "costs":
        lines = header("SixDoubleCapHighCosts", ["DoubleDCFHighParameters"],
                       "High-region generators and their actual unitary signs.", source="SixDoubleCapHigh.py")
        lines.extend(names)
        for i, p in enumerate(costs):
            lines.extend([f"private def p{i} : List (Term 6) := {lean_terms(p)}", ""])
        lines.extend([
            "private def polys : Fin 10 → List (Term 6) := ![p0,p1,p2,p3,p4,p5,p6,p7,p8,p9]", "",
            "private def costClearingData : Fin 10 → Fin 4 → ℕ := " +
            lean_vector(lean_vector(d[i] for i in (1,2,5,6)) for d in exps), "",
            "private def costClearing (i : Fin 10) : Fin 8 → ℕ :=",
            "  let q := costClearingData i", "  ![0,q 0,q 1,0,0,q 2,q 3,0]", "",
        ])
        return "\n".join(lines) + COSTS
    lines = header("SixDoubleCapHigh", ["SixDoubleCapHighCosts", "ProjectiveSection"],
                   "The high-region integer sign certificate and its budget evaluation.", source="SixDoubleCapHigh.py")
    lines.extend([*names, "open SixDoubleCapHighCosts (gen gen_nonneg)", "",
        f"private def clearing : Fin 8 → ℕ := {lean_vector(D)}", "",
        f"private def box : Fin 6 → ℕ := {lean_vector(box)}", "",
        f"private def multiplier : ℤ := {scale}", "",
        f"private def radix : ℕ := {radix}", "",
        f"private def anchor : Term 6 := ⟨{constant_weight.numerator},![0,2,0,0,0,0]⟩", "",
    ])
    def chunks(codes):
        return [codes[k:k+128] for k in range(0,len(codes),128)]

    lines.append("private def weights : List (Fin 31 × List ℕ) := [")
    weighted = [f"({i},[" + ", ".join(map(str,group)) + "])"
                for i, codes in sorted(grouped_weights.items()) for group in chunks(codes)]
    lines.append("  " + ",\n  ".join(weighted) + "]")
    return "\n".join(lines) + BODY.replace("{width}",str(width))


COSTS = """

private def formulas (p : Fin 6 → ℝ) : Fin 10 → ℝ :=
  let δ := 1+p 0*p 1
  ![joint (p 0) (p 2) (p 3),crossed (p 0) (p 3) (p 4),spectralDff (p 0) (p 3) (p 4),
    crossed (p 0) (p 3) (p 4+p 2),spectralDff (p 0) (p 3) (p 4+p 2),
    crossed (p 2) (p 3) (p 5),spectralDff (p 2) (p 3) (p 5),
    crossed (p 2) (p 3) (p 5+p 0),spectralDff (p 2) (p 3) (p 5+p 0),
    (1+p 5)*(δ*(1+p 3)+p 1)+p 2*(δ*(1-p 3*p 5)-p 1*p 5)]

private theorem powers_at_literal (a b c d e f : ℕ) :
    let p : Fin 6 → ℕ := Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d
      (Fin.cons e (Fin.cons f (Fin.elim0 : Fin 0 → ℕ))))))
    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d ∧ p 4 = e ∧ p 5 = f := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 26000000 in
private theorem cost_value (p : Fin 6 → ℝ) (i : Fin 10) : value p (polys i) = formulas p i := by
  fin_cases i <;>
    (conv_lhs =>
      arg 2
      cbv) <;>
    norm_num [formulas,value,Fin.prod_univ_six,powers_at_literal,joint,crossed,spectralDff,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.cons_val_four] <;> ring

private theorem formula_nonneg {x p z : Fin 6 → ℝ} (h : Parameters x p z) (j : Fin 10) :
    0 ≤ formulas p j := by
  fin_cases j
  · exact h.dff.joint_nonneg
  · exact h.dff.crossed_pos.le
  · exact h.dff.spectral_pos.le
  · exact h.dff.shifted_pos.le
  · exact h.dff.shifted_spectral_pos.le
  · exact h.cff.le
  · exact h.cffSpec.le
  · exact h.cffShiftA.le
  · exact h.cffShiftASpec.le
  · let δ := 1+p 0*p 1
    have hδ : 0 < δ := h.projectedDeltaPos
    have hid : δ*crossed (p 2) (p 5) (p 3+p 1/δ) =
        (1+p 5)*(δ*(1+p 3)+p 1)+p 2*(δ*(1-p 3*p 5)-p 1*p 5) := by
      unfold crossed
      field_simp [hδ.ne']
      ring
    change 0 ≤ (1+p 5)*(δ*(1+p 3)+p 1)+p 2*(δ*(1-p 3*p 5)-p 1*p 5)
    rw [← hid]
    exact mul_nonneg hδ.le h.cffShiftB.le

private def costGen (i : Fin 10) : Expr 6 := LaurentSection.cleared enlarged (costClearing i) (polys i)

private theorem cost_bound (i : Fin 10) :
    (polys i).all (fun t => decide (LaurentSection.termBound enlarged (costClearing i) t)) = true := by
  fin_cases i <;> decide +kernel

private theorem cost_term_bound (i : Fin 10) :
    ∀ t ∈ polys i, LaurentSection.termBound enlarged (costClearing i) t := by
  intro t ht
  exact of_decide_eq_true ((List.all_eq_true.mp (cost_bound i)) t ht)

private theorem same_factors : enlarged.factor = original.factor := rfl

private theorem cost_scale_pos {x p z : Fin 6 → ℝ} (h : Parameters x p z) (i : Fin 10) :
    0 < scalarProduct enlarged z (costClearing i) := by
  have he : scalarProduct enlarged z (costClearing i) = scalarProduct original z (costClearing i) := by
    unfold scalarProduct
    rw [same_factors]
  rw [he]
  exact DoubleDCFHighParameters.scale_pos h (costClearingData i 0) (costClearingData i 1)
    (costClearingData i 2) (costClearingData i 3)

private theorem costGen_value {x p z : Fin 6 → ℝ} (h : Parameters x p z) (i : Fin 10) :
    (costGen i).value z = scalarProduct enlarged z (costClearing i)*formulas p i :=
  (LaurentSection.cleared_value enlarged (costClearing i) (polys i) p z h.enlarged_rep
    (cost_term_bound i)).trans (congrArg (scalarProduct enlarged z (costClearing i) * ·) (cost_value p i))

private theorem costGen_nonneg {x p z : Fin 6 → ℝ} (h : Parameters x p z) (i : Fin 10) :
    0 ≤ (costGen i).value z := by
  rw [costGen_value h i]
  exact mul_nonneg (cost_scale_pos h i).le (formula_nonneg h i)

private def pairs : Fin 21 → Fin 7 × Fin 7 := ![(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),
  (1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

private def entry (i : Fin 7) : Expr 6 := if h : i.val < 6 then coordinate ⟨i.val,h⟩ else constant 1

private def squareGen (i : Fin 21) : Expr 6 := power (sub (entry (pairs i).1) (entry (pairs i).2)) 2

def gen (i : Fin 31) : Expr 6 := Fin.addCases (motive := fun _ : Fin (10+21) => Expr 6) costGen squareGen i

theorem gen_nonneg {x p z : Fin 6 → ℝ} (h : Parameters x p z) (i : Fin 31) :
    0 ≤ (gen i).value z := by
  refine Fin.addCases (motive := fun i : Fin (10+21) => 0 ≤ (gen i).value z) ?_ ?_ i
  · intro j
    rw [gen,Fin.addCases_left]
    exact costGen_nonneg h j
  · intro j
    rw [gen,Fin.addCases_right]
    simp only [squareGen,power_value]
    exact sq_nonneg _

end OMA.MDO4.SixDoubleCapHighCosts
"""


BODY = """

private def weighted : List (Fin 31 × List ℕ) → Expr 6
  | [] => constant 0
  | (i,codes) :: l => .add (.mul (.table (ProjectiveSection.natTable radix codes)) (gen i)) (weighted l)

private theorem weighted_nonneg {x p z : Fin 6 → ℝ} (h : Parameters x p z) (l : List (Fin 31 × List ℕ)) :
    0 ≤ (weighted l).value z := by
  induction l with
  | nil => simp [weighted]
  | cons t l ih =>
    obtain ⟨i,codes⟩ := t
    exact add_nonneg (mul_nonneg (SectionPolynomial.value_nonneg z h.nonneg _
      (ProjectiveSection.natTable_nonneg radix codes)) (gen_nonneg h i)) ih

private def cleared : Expr 6 := LaurentSection.cleared original clearing (terms 41)

private def residual : Expr 6 := sub (.mul (constant multiplier) cleared) (.add (.table [anchor]) (weighted weights))

private theorem bounded_terms : (terms 41).all (fun t => decide (LaurentSection.termBound original clearing t)) = true := by
  decide +kernel

private theorem checked : SectionExpression.checkNonnegativeAt box {width} residual = true := by
  simp only [SectionExpression.checkNonnegativeAt,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 12000000 in
private theorem anchor_pos {x p z : Fin 6 → ℝ} (h : Parameters x p z) : 0 < value z [anchor] := by
  have ha : 0 < (anchor.coefficient : ℝ) := by norm_num [anchor]
  have he : value z [anchor] = (anchor.coefficient : ℝ)*z 1^2 := by
    simp [anchor,value,Fin.prod_univ_six,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three,Matrix.cons_val_four]
  rw [he]
  exact mul_pos ha (pow_pos h.firstPos 2)

/-- Strict positivity on the complementary high region with the last coefficient positive. -/
theorem evaluate_pos_of_high (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : DoubleDCFHighParameters.Budget U x) (hp : 0 < x 5) (hcap : 1-x 0*x 1 < x 1*x 2) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (terms 41)) := by
  obtain ⟨p,z,h⟩ := DoubleDCFHighParameters.exists_parameters U x hx hc hp hcap
  have hb (t : Term 6) (ht : t ∈ terms 41) : LaurentSection.termBound original clearing t :=
    of_decide_eq_true ((List.all_eq_true.mp bounded_terms) t ht)
  have he : cleared.value z = scalarProduct original z clearing*value x (terms 41) :=
    LaurentSection.cleared_value original clearing _ x z h.original_rep hb
  have hr := SectionExpression.nonneg_of_checkNonnegativeAt box {width} residual checked z h.nonneg
  simp only [residual,sub_value,Expr.value,constant_value,he] at hr
  have hv : 0 < (multiplier : ℝ)*(scalarProduct original z clearing*value x (terms 41)) := by
    linarith only [hr,anchor_pos h,weighted_nonneg h weights]
  have hs : 0 < scalarProduct original z clearing := DoubleDCFHighParameters.scale_pos h _ _ _ _
  have hm : 0 < (multiplier : ℝ) := by norm_num [multiplier]
  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial]
  exact (mul_pos_iff_of_pos_left hs).1 ((mul_pos_iff_of_pos_left hm).1 hv)

end OMA.MDO4.SixDoubleCapHigh
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--part", choices=("costs", "sign"), default="sign")
    args = parser.parse_args()
    args.destination.write_text(render(args.part), encoding="utf8", newline="\n")
