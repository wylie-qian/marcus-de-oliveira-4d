"""An exact obstruction to the conditional two-row Hadamard relaxation.

The weights satisfy all 48 tests with one row supported on a prescribed
column, one constant row, and arbitrary real values in the other two
rows. For the active rows i and j, let W be their conditional weight
matrix, omitting the prescribed column c. With row k fixed to c, the
tests follow from W^T diag(B_i)^(-1) W <= B[k,c] diag(B_j).

The weights also have nonnegative assignment variance, so every test
with two varying rows and two constant rows holds by JointTwoRowTests.
The unrestricted four-row inequality fails at an explicit integer test.
The same weights violate relative facets in all 24 row orders.
"""

from fractions import Fraction
from itertools import combinations, product
from math import prod

from Certificate import PERMUTATIONS, ROWS, check, term_slacks
from FacetCertificate import determinant
from RelaxedWitness import (
    SMALL_CONTACTS,
    SMALL_MAXIMUM,
    SMALL_NODE_DENOMINATOR,
    SMALL_NODES,
    SMALL_NORMAL,
    verify_all_orders,
    verify_spectrum,
)


DENOMINATOR = 100_000
NUMERATORS = (
    -3, 356, -42, 576, -253, -34,
    356, 66446, -253, 9820, 4685, 576,
    576, 4685, -34, -253, 76, 690,
    9820, -253, 576, -42, 690, 1239,
)
MEAN = Fraction(483_982_036_907_820, DENOMINATOR * SMALL_NODE_DENOMINATOR**3)
DISPLACEMENT_MARGINALS = (60, 8163, 574, 1203)


def leading_minors(matrix):
    return tuple(determinant([row[:size] for row in matrix[:size]])
                 for size in range(1, len(matrix) + 1))


def conditional_minors(weights, B):
    """Return the Sylvester minors for every conditional operator bound."""
    certificates = []
    for fixed_row in ROWS:
        other_rows = tuple(row for row in ROWS if row != fixed_row)
        for fixed_col in ROWS:
            cols = tuple(col for col in ROWS if col != fixed_col)
            for i, j in combinations(other_rows, 2):
                W = [
                    [sum(weight for p, weight in weights.items()
                         if (p[fixed_row - 1], p[i - 1], p[j - 1]) == (fixed_col, a, b))
                     for b in cols]
                    for a in cols
                ]
                schur = [
                    [(B[fixed_row, fixed_col] * B[j, b] if b == c else 0)
                     - sum(W[s][r] * W[s][t] / B[i, a] for s, a in enumerate(cols))
                     for t, c in enumerate(cols)]
                    for r, b in enumerate(cols)
                ]
                certificates.append(leading_minors(schur))
    return tuple(certificates)


def assignment_variance_minors(weights, B):
    # Subtract row and column constants to set the last row and column
    # of a cost matrix to zero. The assignment cost then changes by a
    # common constant, which leaves its variance unchanged.
    cells = tuple(product(ROWS[:-1], repeat=2))
    covariance = [
        [sum(weight for p, weight in weights.items() if p[i - 1] == a and p[j - 1] == b)
         - B[i, a] * B[j, b]
         for j, b in cells]
        for i, a in cells
    ]
    return leading_minors(covariance)


def unrestricted_test(weights, B):
    test = ((4, -2, 4, -3), (-2, 4, 3, -4), (1, 2, -5, 1), (-2, -1, 1, -5))
    signed_value = sum(weight * prod(test[i - 1][p[i - 1] - 1] for i in ROWS)
                       for p, weight in weights.items())
    energies = tuple(sum(B[i, j] * test[i - 1][j - 1]**2 for j in ROWS) for i in ROWS)
    check(signed_value == Fraction(807578, DENOMINATOR), "Incorrect test value")
    check(energies == tuple(Fraction(n, 10_000) for n in (53623, 53623, 15049, 15049)),
          "Incorrect test energies")
    check(signed_value**2 > prod(energies), "The unrestricted test must fail")


def verify():
    weights = dict(zip(PERMUTATIONS, (Fraction(n, DENOMINATOR) for n in NUMERATORS)))
    nodes = tuple((Fraction(x, SMALL_NODE_DENOMINATOR), Fraction(y, SMALL_NODE_DENOMINATOR))
                  for x, y in SMALL_NODES)
    blocks = verify_spectrum(nodes, SMALL_NORMAL, weights, SMALL_MAXIMUM, MEAN, SMALL_CONTACTS)
    check(all(value > 0 for value in blocks.values()), "Every block must have positive mass")
    check(all(value > 0 for value in term_slacks(weights, blocks).values()),
          "The squared-atom bounds must all be strict")

    B = {(i, j): blocks[(i,), (j,)] for i in ROWS for j in ROWS}
    check(all(B[i, j] == Fraction(DISPLACEMENT_MARGINALS[(i - 1) ^ (j - 1)], 10_000)
              for i, j in B), "Incorrect singleton marginals")
    conditional = conditional_minors(weights, B)
    check(len(conditional) == 48 and all(len(minors) == 3 for minors in conditional),
          "Incomplete conditional family")
    least = min(value for minors in conditional for value in minors)
    check(least == Fraction(287_834_848_382_407, 390_463_500_000_000_000_000_000_000) > 0,
          "A conditional operator bound fails")
    variance = assignment_variance_minors(weights, B)
    check(len(variance) == 9 and min(variance) > 0, "Assignment variance must be nonnegative")
    unrestricted_test(weights, B)
    print(f"48 conditional contractions and all assignment variances hold. "
          f"The unrestricted four-row test fails. Facet ratio {MEAN / SMALL_MAXIMUM}.")
    verify_all_orders(nodes, weights)


if __name__ == "__main__":
    verify()
