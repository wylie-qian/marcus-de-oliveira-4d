"""Render the shared DCF/DFF checks for three six-axis supports."""

import argparse
from collections import Counter
from itertools import combinations
import json
from math import comb, lcm
from pathlib import Path

from FiveChamberData import HERE, lean_terms, lean_vector
from HoldenFiveCycles import add, monomials, multiply, scale
from IsoclinicGlobal import require
from SixChamberData import header, load_inputs


ROWS = (33, 37, 41, 42)
AXES = (0, 1, 3, 9, 10)
SOURCE = "SixProjectedDFF.py"


def generators():
    def t(words):
        return monomials("abcxy", words)

    one, a, b, c, f, g = (t(word) for word in ("1", "a", "b", "c", "x", "y"))

    def crossed(G):
        return add(multiply(add(one, f), add(one, G)), multiply(a, add(one, scale(multiply(f, G), -1))))

    def spectral(G):
        P = add(t("aa"), a, one)
        Q = add(one, a, scale(t("aa"), -2))
        return add(multiply(P, add(f, G)), one, a, multiply(Q, multiply(f, G)))

    gs = add(c, f, scale(t("acx"), -1)), crossed(g), spectral(g), crossed(add(g, c)), spectral(add(g, c))
    differences = (add(x, scale(y, -1)) for x, y in combinations((a, b, c, f, g, one), 2))
    return [*gs, *(multiply(p, p) for p in differences)]


def projection(p):
    degree = max(sum(e[1:]) for e in p)
    result = Counter()
    bound = 0
    for e, k in p.items():
        extra = degree-sum(e[1:])
        bound = max(bound, e[0]+extra, e[1]+extra, *e[2:])
        for j in range(extra+1):
            result[e[0]+j,e[1]+j,*e[2:]] += k*comb(extra,j)
    return degree, bound, {e: k for e, k in result.items() if k}


def certificate(p, weights, extra=()):
    degree, bound, q = projection(p)
    gs = [*generators(), *extra]
    multiplier = lcm(*(b for _, _, _, b in weights))
    result = Counter({e: c*multiplier for e,c in q.items()})
    data = []
    for i, powers, a, b in weights:
        require(a >= 0 and b > 0 and 0 <= i < len(gs), "Invalid cone entry")
        c = a*(multiplier//b)
        data.append(f"(⟨{c}, {lean_vector(powers)}⟩,{i})")
        for e, k in gs[i].items():
            shifted = tuple(x+y for x,y in zip(e,powers,strict=True))
            bound = max(bound, *shifted)
            result[shifted] -= c*k
        # The factored cost expression can have latent degrees that cancel.
        bound = max(bound, max(powers)+2)
    require(min(result.values()) >= 0, "Negative exact remainder")
    return degree, bound, multiplier, dict(result), "[" + ",\n    ".join(data) + "]"


def render(j):
    tables, _, _, _, _ = load_inputs()
    axes, q = tables[6][j]
    require(set(AXES) <= set(axes), "The DCF/DFF support changed")
    extra, = set(axes)-set(AXES)
    k = axes.index(extra)
    ps = [{e[:k]+e[k+1:]: c for e,c in q.items() if e[k] == r} for r in range(3)]
    require(ps[0] == tables[5][18][1] and tables[5][18][0] == AXES, "The exact lower anchor changed")
    require(sum(map(len,ps)) == len(q), "The spectator degree exceeds two")
    low = j == 41
    if low:
        raw = json.loads((HERE / "double-dcf-cap.json").read_text(encoding="utf8"))["low"]
        extra = [add(monomials("abcxy", "1 ab"), scale(monomials("abcxy", "bc"), -1))]
    else:
        raw = json.loads((HERE / "dff-projected-weights.json").read_text(encoding="utf8"))[str(j)]
        extra = []
    name = "SixDoubleCapLow" if low else f"SixProjectedDFF{j}"
    costs = "DoubleDCFCapLow" if low else "FiveDFFGenerators"
    signs = "(hg : FiveDFFCosts.Signs z)"
    cap_arg = " hcap" if low else ""
    if low:
        signs += " (hcap : 0 ≤ DoubleDCFCapLow.cap.value z)"
    lines = header(name, [costs, "FiveCompleteSigns", "SixSectionData", "SectionCombination"],
                   "A six-axis sign certificate from projected DCF/DFF slopes.", source=SOURCE)
    lines.extend([
        "open scoped BigOperators Matrix", "open SectionPolynomial (Term value)",
        f"open {costs} (generator generator_nonneg)",
        "open SectionEmbedding (liftTable)", "open SectionFactorBudget (PositiveOnBudget)",
        "open SixSectionData (axes terms)", "",
        f"private def keep : Fin 5 ↪ Fin 6 := ⟨{lean_vector(axes.index(i) for i in AXES)}, by decide +kernel⟩", "",
        "set_option maxRecDepth 28000", "set_option maxHeartbeats 0", "",
    ])
    for r, p in enumerate(ps[1:],1):
        D, d, q, remainder, weights = certificate(p, raw[r-1], extra)
        lines.extend([
            f"private def slope{r} : List (Term 5) := {lean_terms(p)}", "",
            f"private def remainder{r} : List (Term 5) := {lean_terms(remainder)}", "",
            f"private def weights{r} : List (Term 5 × Fin {20+len(extra)}) := {weights}", "",
            f"private theorem checked{r} : PrincipalNumerator.check {d} {D} {q} slope{r} remainder{r} generator weights{r} = true := by",
            "  decide +kernel", "",
            f"private theorem slope{r}_nonneg (x z : Fin 5 → ℝ) (u : ℝ)",
            f"    (h : PrincipalNumerator.Coordinates x z u) (hz : ∀ i, 0 ≤ z i) {signs} :",
            f"    0 ≤ value x slope{r} :=",
            f"  PrincipalNumerator.nonneg_of_check {d} {D} {q} _ _ _ _ checked{r} x z u h hz (generator_nonneg z hg{cap_arg})", "",
        ])
    spectator_powers = [lean_vector(p if i == k else 0 for i in range(6)) for p in (1,2)]
    intro = [f"theorem evaluate_pos : PositiveOnBudget (axes {j}) (terms {j}) := by", "  intro U x hx hc"]
    if low:
        intro = [
            "theorem evaluate_pos_of_cap (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)",
            "    (hc : (∑ i, x i * BlockGapCoordinates.ordinaryCost (weight U) (axes 41 i)) <",
            "      -BlockGapCoordinates.expectation (weight U) BlockGapCoordinates.exceptional)",
            "    (hcap_input : x 1*x 2 ≤ 1-x 0*x 1) :",
            "    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (terms 41)) := by",
        ]
    lines.extend([
        "private def coefficients : Fin 3 → List (Term 5) := ![FiveSectionData.terms 18,slope1,slope2]", "",
        "private def lifted (r : Fin 3) : List (Term 6) := liftTable keep (coefficients r)", "",
        f"private def termsInSpectator : List (Term 6 × Fin 3) := [(⟨1,{spectator_powers[0]}⟩,1),(⟨1,{spectator_powers[1]}⟩,2)]", "",
        f"private theorem identity_checked : SectionCombination.check 3 1 1 (terms {j}) lifted 0 [] termsInSpectator = true := by",
        "  decide +kernel", "",
        "/-- Strict positivity of the matching slice under its actual unitary budget. -/",
        *intro,
        f"  have hc' := SectionEmbedding.restrict_budget U 0 FiveDFFCosts.axes (axes {j}) keep (by decide +kernel) x hx hc",
        "  let y := x ∘ keep",
        "  let V := BudgetSymmetry.stabilizerUnitary 0 U",
        "  have hy (i : Fin 5) : 0 ≤ y i := hx (keep i)",
        "  obtain ⟨u,z,hz,hn,hg⟩ := FiveDFFCosts.project_signs V y hy hc'",
        *(["  have hcap := DoubleDCFCapLow.cap_nonneg hz hcap_input"] if low else []),
        "  have hpos := FiveCompleteSigns.evaluate_pos 18 V y hy hc'",
        "  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] at hpos ⊢",
        "  have hh (i : Fin 3) : 0 ≤ value y (coefficients i) := by",
        "    fin_cases i",
        "    · exact hpos.le",
        f"    · exact slope1_nonneg y z u hz hn hg{cap_arg}",
        f"    · exact slope2_nonneg y z u hz hn hg{cap_arg}",
        f"  apply SectionCombination.value_pos_of_check 3 1 1 (terms {j}) lifted 0 [] termsInSpectator identity_checked x hx",
        "  · rw [lifted,SectionEmbedding.value_lift keep keep.injective]",
        "    change 0 < value y (FiveSectionData.terms 18)",
        "    exact hpos",
        "  · intro p _",
        "    simpa only [lifted,SectionEmbedding.value_lift keep keep.injective] using hh p.2", "",
        f"end OMA.MDO4.{name}", "",
    ])
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("row", type=int, choices=ROWS)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    args.destination.write_text(render(args.row), encoding="utf8", newline="\n")
