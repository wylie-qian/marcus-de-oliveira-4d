"""Verify a separating functional for the quadratic term-bound cone.

Let A have the constant row and the nine upper-left singleton indicator rows,
and let t, S be the rational first moments and symmetric moment matrix below.
The rows of A are independent. In any relation on the rows, compare a permutation
with i → a and 4 → 4 to the permutation swapping those two images. This forces
the coefficient of the (i, a) upper-left singleton to vanish. The constant
coefficient then vanishes too.

Choose a right inverse R of A. With e_0 the first coordinate vector, set
d = t - R A t and r = R e_0. The matrix M = R S R^T + d r^T + r d^T
satisfies A M A^T = S and M 1 = t because S e_0 = A t and R^T 1 = e_0.
Thus L(w_p w_q) = M[p,q] defines the desired linear functional on homogeneous
quadratics. The checks show positivity on block masses times total mass,
products of singleton masses, and the term bounds for every real splitting
coefficient. The functional evaluates the specific facet gap to a negative number.
"""

import json
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path


INDEX = range(4)
PAIRS = tuple(combinations(INDEX, 2))
PERMUTATIONS = tuple(permutations(INDEX))


def verify(condition, message):
    if not condition:
        raise ValueError(message)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def multiply(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c


def determinant(rows):
    if not rows:
        return 1
    return sum((-1)**i * x * determinant([r[:i] + r[i+1:] for r in rows[1:]])
               for i, x in enumerate(rows[0]))


def coefficients(i, a):
    """Coordinates of B(i,a) in (total mass, upper-left 3 by 3 B)."""
    if i < 3 and a < 3:
        return tuple(int(j == 3*i + a + 1) for j in range(10))
    if i < 3:
        return (1,) + tuple(-int(k == i) for k, _ in product(range(3), repeat=2))
    if a < 3:
        return (1,) + tuple(-int(b == a) for _, b in product(range(3), repeat=2))
    return (-2,) + (1,)*9


def verify_certificate(data):
    scale = data["m"]
    weights = data["t"]
    moment = data["matrix"]
    verify(scale > 0 and len(weights) == 24 and sum(weights) == scale, "Invalid mass")
    verify(len(moment) == 10 and all(len(row) == 10 for row in moment), "Invalid moment matrix size")
    verify(tuple(zip(*moment)) == tuple(map(tuple, moment)), "The moment matrix must be symmetric")

    singleton = tuple(sum(w for p, w in zip(PERMUTATIONS, weights) if p[i] == a)
                      for i, a in product(INDEX, repeat=2))
    verify(min(singleton) >= 0, "A singleton marginal is negative")
    first_row = [scale] + [singleton[4*i+a] for i,a in product(range(3),repeat=2)]
    verify(moment[0] == first_row, "Inconsistent first row of moment matrix")

    for (i, j), (a, b) in product(PAIRS, repeat=2):
        mass = sum(w for p, w in zip(PERMUTATIONS, weights) if {p[i], p[j]} == {a, b})
        verify(mass >= 0, "A pair marginal is negative")

    # Separate these same block masses from any weights satisfying the actual
    # term bounds, even after changing the weights within their marginal fiber.
    verify(max(singleton)*3 <= scale, "A singleton exceeds one third")
    verify(max(singleton[5*i] for i in INDEX)*10 <= scale, "A diagonal singleton exceeds one tenth")
    fiber = [p for p in PERMUTATIONS if {p[0], p[1]} == {0, 3}]
    fixes = sum(any(p[i] == i for i in INDEX) for p in fiber)
    mass = Fraction(sum(w for p, w in zip(PERMUTATIONS, weights) if p in fiber), scale)
    # A fixed position gives squared cap at most 1/270 < (1/16)^2.
    # With no fixed position all four entries are bounded by one third.
    bound = Fraction(fixes, 16) + Fraction(len(fiber)-fixes, 9)
    verify(mass == Fraction(8, 25) > bound == Fraction(43, 144), "Missing obstruction to redistribution")

    coords = tuple(coefficients(i, a) for i,a in product(INDEX, repeat=2))
    Q = tuple(tuple(dot(x, tuple(dot(row, y) for row in moment)) for y in coords) for x in coords)
    verify(min(min(row) for row in Q) >= 0, "Some product moment is negative")
    failed_nonlinear = 0
    for w, p in zip(weights, PERMUTATIONS):
        edges = tuple(4*i+p[i] for i in INDEX)
        for k in range(1, 4):
            l, r = (j for j in INDEX if j != 0 and j != k)
            verify(w*w <= Q[edges[0]][edges[k]] * Q[edges[l]][edges[r]],
                   "Some quadratic term constraint fails")
        if w*w * scale*scale > (singleton[edges[0]] * singleton[edges[1]] *
                                  singleton[edges[2]] * singleton[edges[3]]):
            failed_nonlinear += 1

    denominator = data["d"]
    nodes = data["columns"]
    vertices = []
    for p in PERMUTATIONS:
        x, y, z = [nodes[i] for i in p[:3]]
        P = multiply(x, (denominator+y[0], y[1]))
        vertices.append((denominator*P[0], denominator*P[1], *multiply(P, z)))
    *normal, offset = data["plane"]
    verify(any(normal[2:]), "The normal must act on the second complex coordinate")
    heights = tuple(dot(normal, v) for v in vertices)
    verify(max(heights) == -offset, "Incorrect height")
    ties = [list(p) for p, h in zip(PERMUTATIONS, heights) if h == -offset]
    verify(ties == data["tie"], "Incorrect list of maximizing permutations")
    contact = tuple(v for v, h in zip(vertices, heights) if h == -offset)
    verify(len(contact) == 4, "The contact set has the wrong size")
    directions = [tuple(x-y for x,y in zip(v,contact[0])) for v in contact[1:]]
    verify(any(determinant([tuple(row[j] for j in cols) for row in directions])
               for cols in combinations(INDEX,3)), "The four contact points must be affinely independent")
    verify(len(set(heights)) > 1, "The polytope does not span four dimensions")
    excess = dot(heights, weights) + scale*offset
    verify(excess == data["gap_num"] > 0, "The facet excess does not separate")
    print(f"Exact facet excess: {Fraction(excess, scale * denominator**3)}")
    print(f"Original term inequalities failed by the first moments: {failed_nonlinear}")
    print(f"Fixed block mass {mass} exceeds the upper bound {bound} under any redistribution")


if __name__ == "__main__":
    certificate = Path(__file__).with_name("term-cone.json")
    verify_certificate(json.loads(certificate.read_text(encoding="utf-8")))
