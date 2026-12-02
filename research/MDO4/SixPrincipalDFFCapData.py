"""Render the sparse Lean data for the two principal DFF charts."""

import argparse
import json
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import lcm, prod
from pathlib import Path

from FiveChamberData import HERE, lean_terms, lean_vector
from HoldenDoubleCap import A, T, C, F, G, H, ONE, check_cone, product
from HoldenFiveCycles import add, scale
from HoldenPrincipalDFFCap import bounded_a, generators, data, shift_a, squares
from IsoclinicGlobal import require
from SixChamberData import header


COORDINATES = (A, T, C, F, G, H, ONE)
PAIRS = tuple(combinations(range(7), 2))
PRODUCT_PAIRS = tuple(combinations_with_replacement(range(11), 2))


def box(p):
    return [max(e[i] for e in p) for i in range(6)]


def size(p):
    return sum(abs(c) for c in p.values())


def chart_data(p, small, projected, a_degree, delta_degree):
    """Clear the geometric chart and bound the size of its syntax tree."""
    r = add(ONE, A)
    delta_top = add(r if small else ONE, product(A if small else r, add(T, C)))
    factors = (A, r, T, C, F, G, H, delta_top)
    factor_sizes = tuple(map(size, factors))
    factor_boxes = tuple(map(box, factors))
    degrees = [0] * 6
    mass = 0
    images = []
    for (a, *e), c in p.items():
        free = sum(e) if not projected else 0
        exponents = [a if small else 0,
                     a_degree - a + free if small else a,
                     *e, delta_degree - free]
        require(min(exponents) >= 0, "The clearing powers do not cover the denominators")
        images.append(scale(product(*(f for f, k in zip(factors, exponents, strict=True) for _ in range(k))), c))
        mass += abs(c) * prod(s**k for s, k in zip(factor_sizes, exponents, strict=True))
        for i in range(6):
            degrees[i] = max(degrees[i], sum(k * d[i] for k, d in zip(exponents, factor_boxes, strict=True)))
    return add(*images), mass, degrees


def chart_certificate(name, q, target, anchor, sources, raw, boundary):
    small = name == "small"
    transform = bounded_a if small else shift_a
    a_degree = max(e[0] for e in target)
    delta_degree = max(sum(e[1:]) for e in q)
    a_clear = a_degree - delta_degree if small else 0
    main, mass, degrees = chart_data(q, small, False, a_clear, delta_degree)
    require(main == transform(target), "The target's Laurent chart is incorrect")
    anchor_image, anchor_mass, anchor_degrees = chart_data(boundary, small, not small,
                                                          a_clear, delta_degree if small else 0)
    require(anchor_image == (transform(anchor) if not small else
                             add(transform(target), scale(transform(add(target, scale(anchor, -1))), -1))),
            "The strict anchor uses the wrong denominator clearing")
    gen_expr, gen_images, gen_sizes, gen_boxes = [], [], [], []

    def record(code, image, mass, deg):
        gen_expr.append(code)
        gen_images.append(image)
        gen_sizes.append(mass)
        gen_boxes.append(deg)

    base_count = 13 if small else 6
    for i, p in enumerate(sources[:base_count]):
        if not small and i == 5:
            record(".four", anchor_image, anchor_mass, anchor_degrees)
            continue
        degree = max(e[0] for e in p) if small else 0
        image, m, d = chart_data(p, small, True, degree, 0)
        require(image == transform(p), f"Incorrect chart on cost {i}")
        record(f".cost {i}", image, m, d)

    r = add(ONE, A)
    for shifted in (True, False):
        for (i, j), p in zip(PAIRS, squares(), strict=True):
            left, right = COORDINATES[i], COORDINATES[j]
            if shifted and i == 0:
                if small:
                    right = product(r, right)
                else:
                    left = r
            difference = add(left, scale(right, -1))
            image = product(difference, difference)
            require(image == (transform(p) if shifted else p), "Incorrect chart on a square")
            record(f".square {str(shifted).lower()} {i} {j}", image,
                   (size(left) + size(right))**2, [2*max(a,b) for a,b in zip(box(left), box(right), strict=True)])

    for i, j in PRODUCT_PAIRS:
        record(f".mul ({gen_expr[i]}) ({gen_expr[j]})", product(gen_images[i], gen_images[j]),
               gen_sizes[i] * gen_sizes[j], [a+b for a,b in zip(gen_boxes[i], gen_boxes[j], strict=True)])

    anchor_factor, raw_weights = raw
    difference = add(scale(main, anchor_factor), scale(anchor_image, -1))
    check_cone(difference, gen_images, raw_weights)
    common = lcm(*(b for _, _, _, b in raw_weights))
    radix = 1 + max(max(e) for _, e, _, _ in raw_weights)
    used = sorted(set(i for i, _, _, _ in raw_weights))
    packed = defaultdict(list)
    for i, e, a, b in raw_weights:
        weight = Fraction(a,b)*common
        require(weight > 0 and weight.denominator == 1, "A packed weight must be a positive integer")
        k = weight.numerator
        packed[used.index(i)].append(k*radix**6+sum(f*radix**j for j, f in enumerate(e)))
        for j in range(6):
            degrees[j] = max(degrees[j], anchor_degrees[j], e[j]+gen_boxes[i][j])
    total_mass = common*(anchor_factor*mass+anchor_mass)
    total_mass += sum(a*(common//b)*gen_sizes[i] for i, _, a, b in raw_weights)
    return a_clear, delta_degree, anchor_factor*common, common, radix, degrees, total_mass.bit_length(), [gen_expr[i] for i in used], packed


def render_data():
    q = data()
    _, _, _, _, low = generators()
    four = {e:c for e,c in q.items() if e[1] == e[2] == 0}
    three = {e:c for e,c in q.items() if not any(e[3:])}
    lines = header("SixPrincipalDFFCapData", ["SectionPolynomial"],
                   "Sparse source and budget tables for the principal DFF section.", source="SixPrincipalDFFCapData.py")
    lines.extend(["open SectionPolynomial (Term)", "",
                  f"def quotient : List (Term 6) := {lean_terms(q)}", "",
                  f"def boundaryFour : List (Term 6) := {lean_terms(four)}", "",
                  f"def boundaryThree : List (Term 6) := {lean_terms(three)}", ""])
    for i, p in enumerate(low[:13]):
        lines.extend([f"private def cost{i} : List (Term 6) := {lean_terms(p)}", ""])
    lines.extend(["def costs : Fin 13 → List (Term 6) := " + lean_vector(f"cost{i}" for i in range(13)), "",
                  "def costDegree : Fin 13 → ℕ := " + lean_vector(max(e[0] for e in p) for p in low[:13]), "",
                  "end OMA.MDO4.SixPrincipalDFFCapData", ""])
    return "\n".join(lines)


def render_chart(part):
    q = data()
    target, large_anchor, small_anchor, large, small = generators()
    payload = json.loads((HERE / "principal-dff-cap.json").read_text(encoding="utf8"))[part]
    is_small = part == "small"
    region = "x 2 < 1" if is_small else "1 ≤ x 2"
    branch = str(is_small).lower()
    module = "SixPrincipalDFFCap" + part.capitalize()
    boundary = {e: c for e, c in q.items() if not any(e[3:] if is_small else e[1:3])}
    R, D, multiplier, anchor, radix, degrees, width, gs, weights = chart_certificate(
        part, q, target, small_anchor if is_small else large_anchor,
        small if is_small else large, payload, boundary)
    require((R,D) == (int(is_small),7), "Unexpected clearing powers in the target chart")
    lines = header(module, ["SixPrincipalDFFCapCone"],
                   f"The packed sign check in the {part}-pivot region.", source="SixPrincipalDFFCapData.py")
    lines.extend(["open SixPrincipalDFFCapCone (Certificate residue)", "",
                  "set_option maxRecDepth 50000", "set_option maxHeartbeats 0", "",
                  f"private def certificate : Certificate {len(gs)} := ⟨{multiplier},{anchor},{radix},",
                  f"  {lean_vector(gs)},", "  ["])
    entries = [f"    ({i},[{', '.join(map(str, codes[k:k+64]))}])"
               for i, codes in sorted(weights.items()) for k in range(0, len(codes), 64)]
    lines.extend([",\n".join(entries) + "]⟩", "",
                  f"private def box : Fin 6 → ℕ := {lean_vector(degrees)}", "",
                  f"private theorem checked : SectionExpression.checkNonnegativeAt box {width} (residue {branch} certificate) = true := by",
                  "  simp only [SectionExpression.checkNonnegativeAt,Bool.and_eq_true,decide_eq_true_eq]",
                  "  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩", "",
                  "/-- Strict positivity in this pivot region on the genuine unitary budget. -/",
                  "theorem evaluate_pos (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)",
                  f"    (hc : SixPrincipalDFFCapParameters.Budget U x) (hr : {region}) :",
                  "    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (SixSectionData.terms 4)) :=",
                  f"  SixPrincipalDFFCapCone.positive {branch} certificate box {width} (by decide +kernel) (by decide +kernel)",
                  "    checked U x hx hc hr", "", f"end OMA.MDO4.{module}", ""])
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--part", choices=("data", "large", "small"), default="data")
    args = parser.parse_args()
    contents = render_data() if args.part == "data" else render_chart(args.part)
    args.destination.write_text(contents, encoding="utf8", newline="\n")
