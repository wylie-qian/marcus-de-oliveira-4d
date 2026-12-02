"""Generate small certificates for the projected DCF/DFF slopes."""

from argparse import ArgumentParser
from collections import Counter
import json
from math import prod

from CompactChamberStraight import degree, mass
from CompactFiveProviders import five_sign
from FiveChamberData import HERE, lean_terms, lean_vector
from HoldenFiveCycles import add, monomials, multiply, scale
from IsoclinicGlobal import require
from SixChamberData import header, load_inputs
from SixProjectedDFF import AXES, ROWS, certificate, generators


ZERO = (0,) * 5
SOURCE = "CompactChamberDFF.py"


def check_data(section, raw, extra):
    free, _, multiplier, remainder, _ = certificate(section, raw, extra)
    require(remainder.get(ZERO, 0) >= 1, "The slope needs a positive constant")
    total = max(map(sum, section))
    common = total - free
    gs = [*generators(), *extra]
    bounds = [3, 6, 12, 9, 19] + [4]*15 + [mass(g) for g in extra]
    weights = [Counter() for _ in gs]
    for i, e, a, b in raw:
        weights[i][tuple(e)] += a*(multiplier//b)

    def added(e):
        return total - sum(e[1:])

    numerator_degrees = tuple(max(e[k] + (added(e) if k < 2 else 0) for e in section) for k in range(5))
    numerator_mass = sum(abs(c)*2**added(e) for e, c in section.items())
    degrees = tuple(max(numerator_degrees[k], *(degree(weights[i], k) + degree(g, k) + (common if k < 2 else 0)
                                              for i, g in enumerate(gs))) for k in range(5))
    height = multiplier*numerator_mass + 2**common*sum(mass(w)*b for w, b in zip(weights, bounds)) + 1
    den = monomials("abcxy", "1 ab")
    final = remainder
    for _ in range(common):
        final = multiply(final, den)
    require(all(c >= 0 for c in add(final, {ZERO: -1}).values()), "The homogeneous remainder sign failed")
    return total, common, multiplier, weights, degrees, height.bit_length()


def render(j, tables):
    axes, q = tables[6][j]
    spectator, = set(axes) - set(AXES)
    k = axes.index(spectator)
    ps = [{e[:k]+e[k+1:]: c for e, c in q.items() if e[k] == r} for r in range(3)]
    require(ps[0] == tables[5][18][1] and tables[5][18][0] == AXES and sum(map(len, ps)) == len(q),
            "The direct lower section and two slopes must recover the whole six-axis table")
    low = j == 41
    if low:
        raw = json.loads((HERE / "double-dcf-cap.json").read_text(encoding="utf8"))["low"]
        extra = [add(monomials("abcxy", "1 ab"), scale(monomials("abcxy", "bc"), -1))]
    else:
        raw = json.loads((HERE / "dff-projected-weights.json").read_text(encoding="utf8"))[str(j)]
        extra = []
    costs = "DoubleDCFCapLow" if low else "FiveDFFGenerators"
    signs = "(hg : FiveDFFCosts.Signs z)" + (" (hcap : 0 ≤ DoubleDCFCapLow.cap.value z)" if low else "")
    cap_arg = " hcap" if low else ""
    name = f"CompactChamberDFF{j}" + ("Low" if low else "")
    imports = ["CompactChamberDFFChart", costs, "FiveCompleteSigns", "SixSectionData", "SectionCombination"]
    lines = header(name, imports, "The projected slope signs with computed numerator remainders.", source=SOURCE)
    lines.extend([
        "open scoped BigOperators Matrix", "open SectionPolynomial (Term value)",
        f"open {costs} (generator generator_nonneg)", "open SectionEmbedding (liftTable)",
        "open SectionFactorBudget (PositiveOnBudget)", "open SixSectionData (axes terms)",
        "open CompactChamberTable (Certificate constTable)", "open CompactChamberDFFChart (denominatorTable slice)", "",
        f"private def keep : Fin 5 ↪ Fin 6 := ⟨{lean_vector(axes.index(i) for i in AXES)}, by decide +kernel⟩", "",
        "set_option Elab.async false", "set_option maxRecDepth 180000", "set_option maxHeartbeats 220000000", "",
    ])
    widths = []
    for r, p in enumerate(ps[1:], 1):
        D, common, m, weights, degrees, bits = check_data(p, raw[r-1], extra)
        widths.append(prod(d+1 for d in degrees)*(bits+1))
        weights_source = "![" + ",\n   ".join(map(lean_terms, weights)) + "]"
        lines.extend([
            f"private def slope{r} : List (Term 5) := slice keep {k} {r} (terms {j})", "",
            f"private def certificate{r} : Certificate 5 {len(weights)} :=",
            f"  ⟨slope{r}, constTable {m},\n   {weights_source},\n   List.replicate {common} denominatorTable, " +
            f"1, {lean_vector(degrees)}, {bits}⟩", "",
            f"private theorem checked{r} : CompactChamberDFFChart.check {D} generator certificate{r} = true := by",
            "  decide +kernel", "",
            f"private theorem slope{r}_nonneg (x z : Fin 5 → ℝ) (u : ℝ)",
            f"    (h : PrincipalNumerator.Coordinates x z u) (hz : ∀ i, 0 ≤ z i) {signs} :",
            f"    0 ≤ value x slope{r} :=",
            f"  (CompactChamberDFFChart.positive_of_check {D} _ _ checked{r} x z u h hz" +
            f" (generator_nonneg z hg{cap_arg})).le", "",
        ])
    powers = [lean_vector(p if i == k else 0 for i in range(6)) for p in (1, 2)]
    intro = [f"theorem evaluate_pos : PositiveOnBudget (axes {j}) (terms {j}) := by", "  intro U x hx hc"]
    wrapper = []
    lower_sign = "FiveCompleteSigns.evaluate_pos 18"
    if j in (37, 41):
        lower_sign = "lower18"
        intro = [f"theorem evaluate_pos_of_lower (lower18 : {five_sign(18)})",
                 f"    : PositiveOnBudget (axes {j}) (terms {j}) := by", "  intro U x hx hc"]
        wrapper = [f"theorem evaluate_pos : PositiveOnBudget (axes {j}) (terms {j}) :=",
                   "  evaluate_pos_of_lower (FiveCompleteSigns.evaluate_pos 18)", ""]
    if low:
        intro = [
            f"theorem evaluate_pos_of_cap_and_lower (lower18 : {five_sign(18)})",
            "    (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)",
            "    (hc : (∑ i, x i * BlockGapCoordinates.ordinaryCost (weight U) (axes 41 i)) <",
            "      -BlockGapCoordinates.expectation (weight U) BlockGapCoordinates.exceptional)",
            "    (hcap_input : x 1*x 2 ≤ 1-x 0*x 1) :",
            "    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (terms 41)) := by",
        ]
        wrapper = [
            "theorem evaluate_pos_of_cap (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)",
            "    (hc : (∑ i, x i * BlockGapCoordinates.ordinaryCost (weight U) (axes 41 i)) <",
            "      -BlockGapCoordinates.expectation (weight U) BlockGapCoordinates.exceptional)",
            "    (hcap : x 1*x 2 ≤ 1-x 0*x 1) :",
            "    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (terms 41)) :=",
            "  evaluate_pos_of_cap_and_lower (FiveCompleteSigns.evaluate_pos 18) U x hx hc hcap", "",
        ]
    lines.extend([
        "private def coefficients : Fin 3 → List (Term 5) := ![FiveSectionData.terms 18, slope1, slope2]", "",
        "private def lifted (r : Fin 3) : List (Term 6) := liftTable keep (coefficients r)", "",
        f"private def termsInSpectator : List (Term 6 × Fin 3) := [(⟨1,{powers[0]}⟩,1),(⟨1,{powers[1]}⟩,2)]", "",
        f"private theorem identity_checked : SectionCombination.check 3 1 1 (terms {j}) lifted 0 [] termsInSpectator = true := by",
        "  decide +kernel", "",
        *intro,
        f"  have hc' := SectionEmbedding.restrict_budget U 0 FiveDFFCosts.axes (axes {j}) keep (by decide +kernel) x hx hc",
        "  let y := x ∘ keep",
        "  let V := BudgetSymmetry.stabilizerUnitary 0 U",
        "  have hy (i : Fin 5) : 0 ≤ y i := hx (keep i)",
        "  obtain ⟨u,z,hz,hn,hg⟩ := FiveDFFCosts.project_signs V y hy hc'",
        *(["  have hcap := DoubleDCFCapLow.cap_nonneg hz hcap_input"] if low else []),
        f"  have hpos := {lower_sign} V y hy hc'",
        "  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] at hpos ⊢",
        "  have hh (i : Fin 3) : 0 ≤ value y (coefficients i) := by",
        "    fin_cases i",
        "    · exact hpos.le",
        f"    · exact slope1_nonneg y z u hz hn hg{cap_arg}",
        f"    · exact slope2_nonneg y z u hz hn hg{cap_arg}",
        f"  apply SectionCombination.value_pos_of_check 3 1 1 (terms {j}) lifted 0 [] termsInSpectator identity_checked x hx",
        "  · rw [lifted, SectionEmbedding.value_lift keep keep.injective]",
        "    change 0 < value y (FiveSectionData.terms 18)",
        "    exact hpos",
        "  · intro p _",
        "    simpa only [lifted, SectionEmbedding.value_lift keep keep.injective] using hh p.2", "",
        *wrapper, f"end OMA.MDO4.{name}", "",
    ])
    return name, "\n".join(lines), widths


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write the generated Lean files")
    args = parser.parse_args()
    tables, *_ = load_inputs()
    for j in ROWS:
        name, source, widths = render(j, tables)
        p = HERE / f"{name}.lean"
        matches = p.is_file() and p.read_text(encoding="utf8") == source
        if args.write and not matches:
            p.write_text(source, encoding="utf8", newline="\n")
        elif not args.write:
            require(matches, f"Generated source changed: {name}")
        print(f"{name}: {len(source.encode())} bytes; packed widths {widths}")
