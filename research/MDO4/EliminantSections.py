"""Check each canonical matching-polynomial section by a polynomial determinant.

Uses python-flint 0.9.0 for exact arithmetic in multivariate integer rings.
The --compare-table option also reconstructs the original interpolation table.
"""
import argparse
from hashlib import sha256
from itertools import combinations
from pathlib import Path

from flint import fmpz_mpoly_ctx

from ContactBudgets import coefficient_sections
from HoldenTriples import block_directions, transpose_action
from IsoclinicGlobal import require
from IsoclinicGlobalClassical import SCALE, certificate_data, interpolate_monomials, quadratic
from SevenContactPolynomial import verify_monomials


def exact_quotient(numerator, denominator):
    quotient, remainder = divmod(numerator, denominator)
    require(not remainder, "Nonzero remainder in a polynomial division")
    return quotient


def determinant(matrix, context):
    """Fraction-free Gaussian elimination with row pivoting."""
    work = [row.copy() for row in matrix]
    size = len(work)
    previous = context.constant(1)
    sign = 1
    for column in range(size - 1):
        choices = [j for j in range(column, size) if work[j][column]]
        if not choices:
            return context.constant(0)
        pivot_row = min(choices, key=lambda j: len(work[j][column]))
        if pivot_row != column:
            work[column], work[pivot_row] = work[pivot_row], work[column]
            sign = -sign
        pivot = work[column][column]
        for i in range(column + 1, size):
            multiplier = work[i][column]
            for j in range(column + 1, size):
                numerator = pivot * work[i][j] - multiplier * work[column][j]
                work[i][j] = exact_quotient(numerator, previous)
        previous = pivot
    return sign * work[-1][-1]


def section(axes, vectors, pencils, shift):
    context = fmpz_mpoly_ctx.get(tuple(f"x{i}" for i in axes))
    coordinates = (context.constant(1), *context.gens())
    indices = (0, *(i + 1 for i in axes))
    weights = tuple(zip(indices, coordinates))
    gap = [sum(t * vectors[a][i] for a, t in weights) for i in range(14)]
    hessian = [[sum(t * pencils[a][i][j] for a, t in weights) for j in range(14)]
               for i in range(14)]
    k = exact_quotient(quadratic(shift, gap), 2)
    p = exact_quotient(quadratic(hessian, gap), 6)

    def at_height(m):
        return determinant([[m * shift[i][j] - hessian[i][j] for j in range(14)]
                            for i in range(14)], context)

    constant, plus, minus, two = (at_height(m) for m in (0, 1, -1, 2))
    odd = exact_quotient(plus - minus, 2)
    second = exact_quotient(plus + minus, 2) - constant
    third = exact_quotient(two - constant - 2 * odd - 4 * second, 6)
    first = odd - third
    # The height polynomial has degree at most three. These are its four
    # exact coefficients. The last quotient extends the expression across k=0.
    square = exact_quotient(-(k**2 * constant + k*p * first + p**2 * second +
                              p**3 * exact_quotient(third, k)), 4)
    root = square.sqrt()
    require(root**2 == square, "The proposed square root fails coefficient comparison")
    zero = (0,) * len(axes)
    if root[zero] < 0:
        root = -root
    require(root[zero] == 1 and root.total_degree() <= 9, "Incorrect matching normalization")
    return root


def normalized_directions(data):
    indices, directions, pencils, shift, even = data
    mirror = transpose_action(indices, directions, pencils, shift)
    actions = even + [tuple(mirror[i] for i in action) for action in even]
    require(len(set(actions)) == 24, "The orbit list needs all physical symmetries")
    vectors, matrices = block_directions(indices, directions, pencils)
    for i in range(14):
        scale = SCALE if i == 0 else 2
        vectors[i] = [exact_quotient(v, scale) for v in vectors[i]]
        matrices[i] = [[exact_quotient(v, scale) for v in row] for row in matrices[i]]
    return actions, vectors, matrices


def representatives(actions, size):
    return sorted({min(tuple(sorted(action[i] for i in axes)) for action in actions)
                   for axes in combinations(range(13), size)})


def write_lean_triples(destination):
    data = certificate_data()
    actions, vectors, matrices = normalized_directions(data)
    covered = {4, 6, 7, 8, 9, 10, 11}
    axes = [item for item in representatives(actions, 3)
            if all(not {action[i] for i in item} <= covered for action in actions)]
    require(len(axes) == 16, "The Lean three-axis target has sixteen residual representatives")
    lines = ["import MDO4.SectionPolynomial", "",
             "/-! The sixteen residual three-axis factors from the exact determinant sections. -/",
             "namespace OMA.MDO4.TripleSectionData", "",
             "private def axisOrder : Fin 16 → Fin 3 → Fin 13 := !["]
    lines.extend("  ![" + ",".join(map(str, item)) + "]" + ("," if i < 15 else "]")
                 for i, item in enumerate(axes))
    lines.extend(["", "private theorem axisOrder_injective : ∀ j, Function.Injective (axisOrder j) := by",
                  "  decide +kernel", "", "/-- The ordered embedding of each residual support. -/",
                  "def axes (j : Fin 16) : Fin 3 ↪ Fin 13 := ⟨axisOrder j, axisOrder_injective j⟩", "",
                  "/-- Terms in lexicographic exponent order, beginning with the positive constant. -/",
                  "def terms : Fin 16 → List (SectionPolynomial.Term 3) := !["])
    for j, item in enumerate(axes):
        polynomial = section(item, vectors, matrices, data[3])
        entries = sorted((tuple(map(int, m)), int(c)) for m, c in polynomial.terms())
        require(entries[0] == ((0, 0, 0), 1), "The first table entry must be the constant one")
        lines.append("  [")
        for i, (powers, coefficient) in enumerate(entries):
            suffix = "," if i+1 < len(entries) else ("]" if j == 15 else "],")
            lines.append(f"    ⟨{coefficient}, ![{','.join(map(str, powers))}]⟩{suffix}")
    lines.extend(["  ]", "", "end OMA.MDO4.TripleSectionData", ""])
    destination.write_text("\n".join(lines), encoding="utf-8")


def verify(compare_table=False):
    data = certificate_data()
    _, directions, pencils, shift, even = data
    actions, vectors, matrices = normalized_directions(data)
    table = None
    if compare_table:
        coefficients = interpolate_monomials(directions, pencils, shift, even)
        table = coefficient_sections(verify_monomials(coefficients))
        del coefficients
    digest = sha256()
    for size, expected in enumerate((1, 3, 9, 25, 51, 81, 106)):
        classes = representatives(actions, size)
        require(len(classes) == expected, "Unexpected number of axis supports")
        for axes in classes:
            root = section(axes, vectors, matrices, shift)
            terms = {tuple(map(int, exponents)): int(value) for exponents, value in root.terms()}
            if table is not None:
                normalized = table(axes)
                at_zero = normalized[(0,) * size]
                require(at_zero > 0 and normalized == {m: at_zero*c for m, c in terms.items()},
                        f"The independent determinant disagrees with the sign table on {axes}")
            digest.update((repr((axes, sorted(terms.items()))) + "\n").encode("ascii"))
        print(f"{size} axes: {expected} exact determinant squares", flush=True)
    print(f"276 normalized sections; SHA-256 {digest.hexdigest()}", flush=True)
    if compare_table:
        print("All coefficients agree with the polynomials used by the sign and Hessian tests.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare-table", action="store_true")
    parser.add_argument("--write-lean-triples", type=Path, metavar="FILE")
    args = parser.parse_args()
    if args.write_lean_triples:
        write_lean_triples(args.write_lean_triples)
    else:
        verify(args.compare_table)
