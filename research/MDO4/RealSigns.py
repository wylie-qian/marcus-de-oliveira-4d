"""Classify the strict sign matrices of real orthogonal matrices of order four.

Row and column sign changes do not affect the localized Leibniz weights.
After putting plus signs in the first row and column, only nine signs remain.
Every pair of distinct rows and every pair of distinct columns must have both
signs among their entrywise products. We enumerate this necessary condition.
The exact orthogonal representatives below show sufficiency up to relabeling.
Jacobi's complementary-minor formula fixes the determinant sign in each
displayed representative's sign region. Zero entries follow by continuity.
"""
from itertools import combinations, permutations, product
from math import prod


N = range(4)
PERMS = tuple(permutations(N))
PAIRS = tuple(combinations(N, 2))
# Expected orbit size, number of negative atoms, common denominator, numerator.
EXAMPLES = (
    (96, 8, 6, ((5, 3, 1, 1), (3, -3, -3, -3), (1, -3, -1, 5), (1, -3, 5, -1))),
    (72, 8, 13, ((4, 10, 7, 2), (10, -1, -2, -8), (7, -2, -4, 10), (2, -8, 10, 1))),
    (6, 4, 2, ((1, 1, 1, 1), (1, -1, -1, 1), (1, -1, 1, -1), (1, 1, -1, -1))),
)


def sign(x):
    if not x:
        raise ValueError("Strict sign expected")
    return 1 if x > 0 else -1


def normalize(s):
    return tuple(tuple(s[i][j] * s[i][0] * s[0][j] * s[0][0] for j in N) for i in N)


def orbit(s):
    return {normalize(tuple(tuple(s[i][j] for j in cols) for i in rows))
            for rows, cols in product(PERMS, repeat=2)}


def mixed_products(s):
    return all(len({a*b for a, b in zip(t, u)}) == 2
               for axes in (s, tuple(zip(*s))) for t, u in combinations(axes, 2))


def determinant_terms(s):
    return tuple((-1)**sum(p[i] > p[j] for i, j in PAIRS) * prod(s[i][p[i]] for i in N)
                 for p in PERMS)


def forced_orientations(s):
    """Return the determinant signs forced by pairs of sign-definite minors."""
    orientations = set()
    for (i, j), (a, b) in product(PAIRS, repeat=2):
        k, l = (u for u in N if u not in (i, j))
        c, d = (v for v in N if v not in (a, b))
        first, second = s[i][a] * s[j][b], s[k][c] * s[l][d]
        if first != s[i][b] * s[j][a] and second != s[k][d] * s[l][c]:
            orientations.add((-1)**(i+j+a+b) * first * second)
    return orientations


def verify():
    possible = set()
    for signs in product((-1, 1), repeat=9):
        s = tuple(tuple(1 if i == 0 or j == 0 else signs[3*(i-1)+j-1] for j in N) for i in N)
        if mixed_products(s):
            possible.add(s)
    covered = set()
    for size, negative, d, matrix in EXAMPLES:
        gram = tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in matrix) for row in matrix)
        expected = tuple(tuple(d*d*int(i == j) for j in N) for i in N)
        if gram != expected or sum(determinant_terms(matrix)) != d**4:
            raise ValueError("The claimed rational representative must be in SO(4)")
        s = tuple(tuple(sign(x) for x in row) for row in matrix)
        current = orbit(s)
        if len(current) != size or covered & current or current - possible:
            raise ValueError("Inconsistent sign orbit")
        if forced_orientations(s) != {1} or determinant_terms(s).count(-1) != negative:
            raise ValueError("Inconsistent determinant sign or negative atoms")
        covered.update(current)
    if covered != possible or len(possible) != 174:
        raise ValueError("The three sign orbits do not exhaust the strict real case")
    print("512 dephased sign matrices, 174 admissible, three realized orbits of sizes 96, 72, 6.")
    print("The representative signs force determinant +1 and respectively 8, 8, 4 negative atoms.")


if __name__ == "__main__":
    verify()
