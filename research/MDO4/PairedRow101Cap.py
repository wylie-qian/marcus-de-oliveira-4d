"""Check the all-positive and all-negative coefficient tests for row 101."""
from HoldenFiveCycles import add, monomials, multiply, scale
from IsoclinicGlobal import require
from PairedRow96Box import ZERO, cleared_rectangles, discriminant
from SectionTree import read_sections


def powers(p, degree):
    out = [{ZERO: 1}]
    for _ in range(degree):
        out.append(multiply(out[-1], p))
    return out


def substitute_first(p, numerator, denominator):
    degree = max(m[0] for m in p)
    n, d = powers(numerator, degree), powers(denominator, degree)
    sections = [{(0, *m[1:]): c for m, c in p.items() if m[0] == j} for j in range(degree + 1)]
    return add(*(multiply(multiply(section, n[j]), d[degree - j]) for j, section in enumerate(sections)))


def verify():
    axes, terms = read_sections()[6][101]
    require(axes == (3, 7, 8, 9, 10, 11), "Incorrect row-101 indexing")
    k, rectangles = cleared_rectangles(axes)
    require(k == monomials("abcdef", "1 b c d e f bd be bf cd ce cf df ef"),
            "The quadratic height must be positive")
    d = discriminant(k, rectangles, ((0, 3), (6, 7)))
    n = scale(monomials("abcdef", "ce"), 2)
    v = monomials("abcdef", "ce c e")
    require(all(c > 0 for m, c in terms if m[0] > 0), "The singleton powers must increase the signed factor")
    q_bound = substitute_first(dict(terms), n, v)
    require(len(q_bound) == 749 and min(q_bound.values()) > 0 and q_bound[(0, 0, 0, 0, 3, 0)] == 1,
            "The signed factor must be positive at the upper bound")
    a = monomials("abcdef", "a")
    negative = scale(substitute_first(d, multiply(n, a), multiply(v, add({ZERO: 1}, a))), -1)
    require(len(negative) == 816 and min(negative.values()) > 0 and negative[(0, 0, 1, 1, 2, 1)] == 4,
            "The paired discriminant must be strictly negative below the upper bound")
    print("Row 101: 749 positive coefficients at the root bound and 816 positive coefficients for the negative paired sign.")


if __name__ == "__main__":
    verify()
