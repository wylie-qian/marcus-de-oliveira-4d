"""Verify one paired discriminant on all four genuine CCF chambers of row 96."""
from itertools import product
from math import comb, prod

from HoldenFiveCycles import add, monomials, multiply, scale
from IsoclinicGlobal import require
from PairedRow96Box import cleared_rectangles, discriminant
from SectionTree import read_sections


# Each vertex is stored with a common factor of two.
VERTICES = (
    ((0, 0, 0), (2, 0, 0), (1, 1, 0), (1, 1, 1)),
    ((2, 0, 0), (2, 2, 0), (1, 1, 0), (1, 1, 1)),
    ((2, 0, 0), (2, 2, 0), (2, 1, 1), (1, 1, 1)),
    ((2, 2, 0), (2, 2, 2), (2, 1, 1), (1, 1, 1)),
)
PAIRS = ((1, 2, 3), (0, 1, 1), (0, 2, 2))
DEGREES = (3, 3, 3, 2, 2, 2)
PAIRING = ((1, 3), (4, 7))


def factors(chamber, weights):
    total = 2 * sum(weights)
    points = tuple(sum(w * v[i] for w, v in zip(weights, VERTICES[chamber], strict=True)) for i in range(3))
    left = tuple((a, total - a) for a in points)
    right = []
    for i, j, start in PAIRS:
        if chamber < start:
            right.append((1, 1, 0))
        else:
            bound = points[i] + points[j]
            right.append((total, bound, bound - total))
    return left, tuple(right)


def mass_bound(polynomial, chamber):
    left, right = factors(chamber, (1, 1, 1, 1))
    sizes = left + tuple((n, d0 + d1) for n, d0, d1 in right)
    return sum(abs(c) * prod(n**m * d**(k-m) for m, k, (n, d) in zip(p, DEGREES, sizes, strict=True))
               for p, c in polynomial.items())


def crossed_coefficients(numerator, denominator0, denominator1):
    return tuple(tuple(
        numerator**i * comb(2-i, j-i) * denominator0**(2-j) * denominator1**(j-i) if j >= i else 0
        for j in range(3)) for i in range(3))


def check_chamber(polynomial, chamber):
    # Each term has exactly this total degree in the four simplex weights.
    # Specializing the first weight to one thus preserves every coefficient.
    degree = 9 + 2 * chamber
    radix = degree + 1
    slots = radix**3
    bound = mass_bound(polynomial, chamber)
    digit_bytes = (bound.bit_length() + 8) // 8
    width = 8 * digit_bytes
    midpoint = 1 << (width - 1)
    base = 2 * midpoint
    mask = ((1 << (width * slots)) - 1) // (base - 1) * midpoint
    left, right = factors(chamber, (1, base, 1 << (width * radix), 1 << (width * radix**2)))
    left_powers = tuple(tuple(n**j * d**(3-j) for j in range(4)) for n, d in left)
    crossed = tuple(crossed_coefficients(*row) for row in right)
    parts = {}
    for powers, c in polynomial.items():
        tail = powers[3:]
        value = c * prod(left_powers[i][p] for i, p in enumerate(powers[:3]))
        parts[tail] = parts.get(tail, 0) + value

    positive = 0
    for digits in product(range(3), repeat=3):
        value = sum(c * prod(g[i][j] for g, i, j in zip(crossed, tail, digits, strict=True))
                    for tail, c in parts.items())
        shifted = value + mask
        require(0 <= shifted < 1 << (width * slots) and shifted & mask == mask,
                f"Negative coefficient in CCF chamber {chamber}, crossed powers {digits}")
        data = shifted.to_bytes(digit_bytes * slots, "little")
        positive += sum(int.from_bytes(data[i:i+digit_bytes], "little") > midpoint
                        for i in range(0, len(data), digit_bytes))
    return positive


def verify():
    axes, terms = read_sections()[6][96]
    require(axes == (3, 4, 5, 8, 9, 11), "Incorrect row-96 indexing")
    k, rectangles = cleared_rectangles(axes)
    require(k == monomials("abcdef", "1 d e f de df ef"), "Incorrect quadratic height")
    paired = discriminant(k, rectangles, PAIRING)
    residual = add(scale(dict(terms), 4), scale(paired, -1))
    require(all(all(m <= d for m, d in zip(p, DEGREES, strict=True)) for p in residual), "Degree cap exceeded")
    singleton = monomials("abcdef", "1 a b c ab ac bc abc")
    require({p: c for p, c in residual.items() if not any(p[3:])} ==
            scale(multiply(multiply(singleton, singleton), singleton), 4), "Incorrect positive anchor")
    for i, vertices in enumerate(VERTICES):
        for j, k, start in PAIRS:
            require(all((v[j] + v[k] - 2) * (1 if i >= start else -1) >= 0 for v in vertices),
                    "A cap crosses the interior of its proposed simplex")
    counts = tuple(check_chamber(residual, j) for j in range(4))
    require(counts == (5660, 9294, 14658, 21851), "Unexpected positive coefficient counts")
    print(f"Row 96: one paired comparison with positive coefficients in all four CCF chambers {counts}.")


if __name__ == "__main__":
    verify()
