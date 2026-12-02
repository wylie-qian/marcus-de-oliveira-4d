"""Evaluate the remaining H2 gap as a homogeneous octic in seven integers.

The six upper-triangular entries of K are in lexicographic order. The
orthogonal matrix is (dI+K)^{-1}(dI-K). Nodes have Gaussian integer
numerators and a positive common denominator e. The four coordinates of
the real functional are integral after a harmless positive rescaling.
"""

from fractions import Fraction
from itertools import combinations
from math import prod

from FacetCertificate import LABELS, NODES, PAIRS, PERMS, determinant, dot, multiply, vertex


def cayley_pencils(d, entries):
    if len(entries) != 6 or d <= 0:
        raise ValueError("Expected six skew entries and a positive denominator")
    plus = [[d * int(i == j) for j in LABELS] for i in LABELS]
    for (i, j), entry in zip(PAIRS, entries):
        plus[i][j], plus[j][i] = entry, -entry
    minus = tuple(zip(*plus))
    return plus, minus


def replacement_det(plus, minus, rows, columns):
    """Generalized Cramer's rule. This determinant equals det(plus) times the minor."""
    replacements = dict(zip(rows, columns))
    return determinant([[minus[i][replacements[j]] if j in replacements else plus[i][j]
                         for j in LABELS] for i in LABELS])


def cayley_gap(d, entries, nodes, e, normal, rows=(0, 1, 2)):
    """Return the octic numerator and its positive denominator for max minus mean."""
    if len(nodes) != 4 or e <= 0 or len(normal) != 4:
        raise ValueError("Expected four nodes, a positive denominator, and four normal coordinates")
    if len(rows) != 3 or len(set(rows)) != 3 or not set(rows) <= set(LABELS):
        raise ValueError("The three retained rows must be distinct elements of {0,1,2,3}")
    plus, minus = cayley_pencils(d, entries)
    det_plus = determinant(plus)
    i, j, l = rows
    top = max(dot(normal, vertex(tuple(s[r] for r in rows), nodes, e)) for s in PERMS)
    scaled_mean = 0
    for subset, coefficients in (((i,), normal[:2]), ((i, j), normal[:2]),
                                 ((i, l), normal[2:]), ((i, j, l), normal[2:])):
        for columns in combinations(LABELS, len(subset)):
            z = (1, 0)
            for column in columns:
                z = multiply(z, nodes[column])
            minor = replacement_det(plus, minus, sorted(subset), columns)
            scaled_mean += e**(3-len(subset)) * dot(coefficients, z) * minor**2
    return top * det_plus**2 - scaled_mean, e**3 * det_plus**2


def verify():
    from Coupling import MATRIX

    entries = (-1, -1, -1, -1, 1, -1)
    plus, minus = cayley_pencils(2, entries)
    det_plus = determinant(plus)
    if det_plus != 49:
        raise ValueError("Incorrect determinant at the Drury–Holden matrix")
    for size in range(1, 5):
        for rows in combinations(LABELS, size):
            for cols in combinations(LABELS, size):
                minor = determinant([[MATRIX[i][j] for j in cols] for i in rows])
                if replacement_det(plus, minus, rows, cols) * 7**size != det_plus * minor:
                    raise ValueError("A cleared minor disagrees with direct integer arithmetic")
    weights = [(-1)**sum(s[i] > s[j] for i, j in PAIRS) * prod(MATRIX[i][s[i]] for i in LABELS)
               for s in PERMS]
    seven_nodes = ((-1, 6), (6, -4), (-1, 5), (-6, 6))
    for nodes, e, normal in ((NODES, 1, (5, 1, -1, 2)), (seven_nodes, 6, (1, -5, -2, -2))):
        for order in PERMS:
            rows = order[:3]
            heights = [dot(normal, vertex(tuple(s[r] for r in rows), nodes, e)) for s in PERMS]
            expected = Fraction(7**4 * max(heights) - dot(weights, heights), 7**4 * e**3)
            actual = cayley_gap(2, entries, nodes, e, normal, rows)
            if Fraction(*actual) != expected or expected < 0:
                raise ValueError("The octic gap disagrees with the signed Leibniz sum")
            scaled = cayley_gap(6, tuple(3*k for k in entries), nodes, e, normal, rows)
            if scaled != tuple(3**8 * value for value in actual):
                raise ValueError("Incorrect homogeneous scaling")
    print("Real Cayley octic agrees with direct minors and signed scores on 48 ordered tests.")


if __name__ == "__main__":
    verify()
