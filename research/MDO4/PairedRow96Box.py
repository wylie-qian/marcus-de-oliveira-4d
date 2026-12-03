"""Check the three-pair exclusion on the bounded singleton part of row 96."""
from math import comb

from HoldenFiveCycles import add, divide_exact, monomials, multiply, scale
from IsoclinicGlobal import require
from PairedSpectralChecks import ALL_PAIRS, CELLS, LINEAR, ONES, SIGNS, gap_coordinates
from SectionTree import read_sections


PAIRED_LABELS = (((0, 1), (5, 7)), ((0, 2), (4, 7)), ((1, 2), (6, 7)))
ZERO = (0,) * 6


def cleared_rectangles(axes):
    reference = gap_coordinates(axes, ZERO)
    directions = tuple(gap_coordinates(axes, tuple(int(i == j) for j in range(6))) for i in range(6))
    forms = []
    for row in LINEAR:
        constant = sum(a * b for a, b in zip(row, reference, strict=True))
        coefficients = [sum(a * (b - c) for a, b, c in zip(row, v, reference, strict=True)) for v in directions]
        terms = ((ZERO, constant), *((tuple(int(i == j) for j in range(6)), c)
                                      for i, c in enumerate(coefficients)))
        forms.append({powers: c for powers, c in terms if c})
    squares = [multiply(v, v) for v in forms]
    k = divide_exact(add(*(scale(v, s * u) for s, u, v in zip(SIGNS, ONES, squares, strict=True))), {ZERO: 2})
    h = divide_exact(add(*(scale(multiply(v, w), s) for s, v, w in zip(SIGNS, forms, squares, strict=True))), {ZERO: 6})
    require(k == monomials("abcdef", "1 d e f de df ef"), "The quadratic height must be positive")
    scaled = [add(scale(h, u), scale(multiply(k, v), -1)) for u, v in zip(ONES, forms, strict=True)]
    # The quadratic height coefficient of each covering rectangle is zero.
    # Divide the rectangle evaluated on K*score by K to keep K*rectangle(score).
    return k, tuple(divide_exact(add(multiply(scaled[j], scaled[l]), scale(multiply(scaled[i], scaled[r]), -1)), k)
                    for i, j, l, r in CELLS)


def discriminant(k, rectangles, label):
    # The cleared rectangles here are K times the real rectangles.
    k2 = multiply(k, k)
    a, b, c = (divide_exact(multiply(rectangles[i], rectangles[j]), k2) for i, j in ALL_PAIRS[label])
    difference = add(a, scale(b, -1), scale(c, -1))
    return add(multiply(difference, difference), scale(multiply(b, c), -4))


def chart(polynomial, axis):
    # Substitute x/(1+x) and clear its denominator once for the whole polynomial.
    degree = max(m[axis] for m in polynomial)
    return add(*({m[:axis] + (m[axis] + j,) + m[axis + 1:]: c * comb(degree - m[axis], j)
                  for j in range(degree - m[axis] + 1)} for m, c in polynomial.items()))


def verify():
    axes, terms = read_sections()[6][96]
    require(axes == (3, 4, 5, 8, 9, 11), "Incorrect row-96 indexing")
    k, rectangles = cleared_rectangles(axes)
    q = dict(terms)
    residual = q
    for variable, label in zip("def", PAIRED_LABELS, strict=True):
        d = discriminant(k, rectangles, label)
        residual = add(residual, scale(multiply(monomials("abcdef", variable), d), -1))
    require(max(sum(m[3:]) for m in residual) == 4, "The fifth crossed degree must cancel")
    # The constant in d,e,f remains the cube of the singleton product.
    singleton = monomials("abcdef", "1 a b c ab ac bc abc")
    require({m: c for m, c in residual.items() if not any(m[3:])} ==
            multiply(multiply(singleton, singleton), singleton), "Incorrect strict anchor")
    for i in range(3):
        residual = chart(residual, i)
    require(len(residual) == 2863 and min(residual.values()) > 0, "The bounded chart must have positive coefficients")
    print("Row 96: all 2,863 coefficients are positive after clearing the bounded singleton chart.")


if __name__ == "__main__":
    verify()
