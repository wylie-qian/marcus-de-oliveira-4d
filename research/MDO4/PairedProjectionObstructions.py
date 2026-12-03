"""Verify three algebraic roots of the paired relaxation using rational interval arithmetic."""

from fractions import Fraction as Q
from itertools import combinations
from math import prod

from HoldenTriples import BLOCKS
from IsoclinicGlobal import BASIS, PERMS, bracket_coordinates, exceptional_value, require
from IsoclinicGlobalClassical import hessian, quadratic
from SectionTree import read_sections


class Polynomial:
    """Univariate polynomial with ascending rational coefficients."""

    def __init__(self, coefficients):
        c = list(map(Q, coefficients))
        while c and not c[-1]:
            c.pop()
        self.coefficients = tuple(c)

    @staticmethod
    def cast(x):
        return x if isinstance(x, Polynomial) else Polynomial((x,))

    def __add__(self, rhs):
        a, b = self.coefficients, self.cast(rhs).coefficients
        c = [Q(0)] * max(len(a), len(b))
        for i, v in enumerate(a):
            c[i] += v
        for i, v in enumerate(b):
            c[i] += v
        return Polynomial(c)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial(-c for c in self.coefficients)

    def __sub__(self, rhs):
        return self + (-self.cast(rhs))

    def __rsub__(self, lhs):
        return self.cast(lhs) + (-self)

    def __mul__(self, rhs):
        a, b = self.coefficients, self.cast(rhs).coefficients
        c = [Q(0)] * max(0, len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i + j] += x * y
        return Polynomial(c)

    __rmul__ = __mul__

    def __pow__(self, power):
        return prod((self for _ in range(power)), start=Polynomial((1,)))

    def __call__(self, x):
        y = Q(0)
        for c in reversed(self.coefficients):
            y = y * x + c
        return y

    def derivative(self):
        return Polynomial(i * c for i, c in enumerate(self.coefficients) if i)

    def interval_coefficients(self, lo, hi):
        """Coefficients of the positive-denominator substitution (lo + hi*t)/(1+t)."""
        n = len(self.coefficients) - 1
        x = Polynomial((lo, hi))
        z = Polynomial((1, 1))
        p = sum((c * x**i * z**(n-i) for i, c in enumerate(self.coefficients)), Polynomial(()))
        return tuple(p.coefficients[i] if i < len(p.coefficients) else 0 for i in range(n+1))


POINTS = range(8)
FOUR_SETS = tuple(s for s in combinations(POINTS, 4) if s[0] == 0)
PAIRS = tuple(combinations(POINTS, 2))
X = Polynomial((0, 1))

CASES = {
    2: ((0, 1, 2, 3, 4, 9), (Q(1,64), Q(1,4), Q(1,6), Q(1,8), 16, X), Q(225871,6071), Q(65183,1752)),
    4: ((0, 1, 2, 3, 7, 8), (Q(1,6), Q(1,4), X, 128, 8, Q(1,8)), Q(2666,11081), Q(4763,19797)),
    5: ((0, 1, 2, 3, 7, 9), (Q(1,2), Q(1,4), Q(1,6), X, Q(1,64), 32), Q(39493,6990), Q(35555,6293)),
}


def complement(indices):
    return tuple(i for i in POINTS if i not in indices)


def pairings(indices):
    a, b, c, d = indices
    return (((a,b), (c,d)), ((a,c), (b,d)))


def rectangle_values(match, scores):
    value = dict(zip(match, scores, strict=True))
    rectangles = {}
    for s in FOUR_SETS:
        a,b,c,d = (value[tuple(sorted(p+q))] for p in pairings(s) for q in pairings(complement(s)))
        rectangles[s] = b*c-a*d
    return rectangles


def paired_discriminants(rectangles):
    def r(indices):
        s = tuple(sorted(indices))
        return rectangles[s if s[0] == 0 else complement(s)]

    for first in PAIRS:
        for second in combinations(complement(first), 2):
            if second <= first:
                continue
            a,b,c,d = complement(first+second)
            x,y,z = (r(first+p)*r(first+q) for p,q in (
                ((a,b),(c,d)), ((a,c),(b,d)), ((a,d),(b,c))))
            yield (x-y-z)**2-4*y*z


def cost_tests(row, x):
    """A violated cost and the other coupled costs retained by the witness."""
    a,b,c,d,e,f = x
    if row == 2:
        merged = (1-a*(b+c))*(d+e+f)-a*(d+e)*f
        ccf = (1+d)*(1+e)+f*(1-d*e)
        return ccf, (merged,)
    if row == 4:
        u = 1-c*(a+b)

        def dff(z):
            return ((u+e)*(u+z)+c*(u*u-e*z),
                    (1+c)*u*u+(1+c+c*c)*u*(e+z)+(1+c-2*c*c)*e*z)

        return d+e-c*d*e, dff(f)+dff(f+d)
    left = (1-a*(b+c))*(d+f)-a*d*f
    right = (1-c*(a+b))*(d+e)-c*d*e
    return left, (right,)


def verify():
    tables = read_sections()[6]
    match, signs, linear, _ = bracket_coordinates()
    shift = hessian(signs, linear, [1]*len(BASIS))
    for row, (axes, args, lo, hi) in CASES.items():
        require(0 < lo < hi and tables[row][0] == axes, f"Invalid row {row} data")
        x = tuple(map(Polynomial.cast, args))
        q = sum(c*prod(v**k for v,k in zip(x, monomial)) for monomial, c in tables[row][1])

        def positive(p):
            c = p.interval_coefficients(lo, hi)
            return bool(c) and min(c) > 0

        require(q(lo)*q(hi) < 0 and (positive(q.derivative()) or positive(-q.derivative())),
                f"Row {row} does not isolate a simple crossing")
        a,b,c = x[:3]
        require(all(positive(p) for p in (a,b,c,1-a,1-b,1-c,2-a-b-c,
                    1-a*(b+c),1-b*(a+c),1-c*(a+b))), f"Row {row} leaves the small principal domain")
        require(all(positive(p) for p in x[3:]), f"Row {row} leaves the six-axis interior")

        g = []
        for j in BASIS:
            p = PERMS[j]
            g.append(exceptional_value(p, 1) + sum(val for val, axis in zip(x, axes)
                     if {p[i] for i in BLOCKS[axis][0]} == set(BLOCKS[axis][1])))
        k = Q(1,2)*quadratic(shift, g)
        height_numerator = Q(1,6)*quadratic(hessian(signs, linear, g), g)
        require(positive(k), f"Row {row} does not have positive K")
        h = [height_numerator-k*gap for gap in g]
        scores = [sum(c*s for c, s in zip(coefficients, h)) for coefficients in linear]
        deltas = list(paired_discriminants(rectangle_values(match, scores)))
        require(len(deltas) == 210 and all(
            all(c >= 0 for c in delta.interval_coefficients(lo, hi)) for delta in deltas),
            f"A paired inequality fails in row {row}")
        violates, retains = cost_tests(row, x)
        require(positive(-violates) and all(map(positive, retains)), f"Incorrect genuine cost signs in row {row}")
        print(f"Row {row}: one simple root in ({lo}, {hi}), positive K, 210 paired inequalities, separated costs.")


if __name__ == "__main__":
    verify()
