"""Exact coefficient audit for the two paired exclusions on six-axis row 87."""
from HoldenFiveCycles import add, monomials, multiply, scale
from IsoclinicGlobal import require
from PairedRow101Cap import substitute_first
from PairedRow96Box import ZERO, cleared_rectangles, discriminant
from SectionTree import read_sections


def first_coefficients(polynomial, degree):
    require(max(m[0] for m in polynomial) == degree, "Unexpected principal degree")
    return [{(0, *m[1:]): c for m, c in polynomial.items() if m[0] == j} for j in range(degree + 1)]


def positive(polynomial, label):
    require(bool(polynomial) and all(c > 0 for c in polynomial.values()), label)


def coordinate_polynomial(terms):
    return monomials("abcdef", terms)


def verify():
    axes, terms = read_sections()[6][87]
    require(axes == (0, 7, 8, 9, 10, 11), "Incorrect row-87 indexing")
    k, rects = cleared_rectangles(axes)
    k0, minus_cross = first_coefficients(k, 1)
    cross = scale(minus_cross, -1)
    m = coordinate_polynomial
    require(cross == m("d e") and k0 == m("1 b c d e f bd be bf cd ce cf df ef"),
            "Incorrect height cut")
    one = m("1")
    p0 = add(k0, m("bc bcd bce bcf de bde cde def bdf cef"))
    h = add(scale(m("bcdef"), 4), scale(p0, -1))
    q = dict(terms)
    q0, q1, q2 = first_coefficients(q, 2)
    require(q0 == scale(multiply(p0, h), -1), "Incorrect constant factor")
    positive(q1, "The linear coefficient must be positive")
    positive(substitute_first(q, one, one), "The signed factor must be positive at one")
    positive(substitute_first(q, k0, cross), "The signed factor must be positive at the height cut")

    # In the low branch q(a)=0 implies 0 <= a < T < 1 and h >= 0.
    t_num, t_den = m("bf"), m("1 b f bf")
    q_at_t = substitute_first(q, t_num, t_den)
    positive(q_at_t, "The signed factor must be positive at the low cutoff")
    u = m("a")
    low = discriminant(k, rects, ((1, 2), (4, 5)))
    low_chart = substitute_first(low, multiply(t_num, u), multiply(t_den, add(one, u)))
    correction = multiply(m("aabbbdff aabbbdfff"), h)
    low_margin = scale(add(low_chart, correction), -1)
    positive(low_margin, "The corrected lower paired discriminant must be negative")
    positive({m: c for m, c in low_margin.items() if m[0] == 0}, "The lower margin must stay strict at u=0")

    # In the high branch q(a)=0 implies q2<0 and a>k0/cross.
    high = discriminant(k, rects, ((0, 1), (6, 7)))
    d0, d1, d2 = first_coefficients(high, 2)
    r0 = add(multiply(q2, d0), scale(multiply(d2, q0), -1))
    r1 = add(multiply(q2, d1), scale(multiply(d2, q1), -1))
    high_margin = add(multiply(cross, r0), multiply(k0, r1))
    positive(r1, "The higher paired residual must increase")
    positive(high_margin, "The higher paired residual must be positive at the height cut")

    counts = tuple(map(len, (q_at_t, low_margin, r1, high_margin)))
    require(counts == (599, 1081, 2067, 4957), "Incorrect certificates or normalization")
    print(f"Row 87: {counts[0]} positive cutoff coefficients, {counts[1]} in the low margin, "
          f"and {counts[2]}/{counts[3]} in the high margins.")


if __name__ == "__main__":
    verify()
