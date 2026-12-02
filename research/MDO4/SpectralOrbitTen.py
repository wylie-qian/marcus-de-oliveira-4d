"""Exact certificate for the eleven ten-contact subsets of a spectral face.

The verifier needs only the standard library. It checks the spectral gradient
identities by coefficient expansion, and the determinant identities by
integer evaluation with rank-based degree bounds. See SpectralOrbitTen.md.
"""

from collections import Counter
from itertools import permutations, product

from BlockCone import (
    PAIR_EVENTS, PERMS, SINGLETONS, exceptional_rays, exceptional_value, extreme_rays, row_reduce,
)
from Certificate import check


BASIS = (0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 16, 18)
# Each entry is (i, j, k, coefficient) in the cubic on the matching coordinates.
CUBIC = (
    (0, 0, 6, -1), (0, 1, 5, 1), (0, 1, 6, 1), (0, 2, 6, 2), (0, 3, 6, -1),
    (0, 4, 6, -1), (0, 5, 6, 1), (0, 6, 6, -1), (0, 6, 7, -1), (0, 6, 8, 1),
    (0, 6, 10, -1), (0, 6, 12, 1), (0, 6, 13, 1), (0, 8, 13, -1), (1, 1, 5, -1),
    (1, 2, 5, -1), (1, 2, 6, -1), (1, 3, 5, 1), (1, 4, 5, 1), (1, 5, 5, -1),
    (1, 5, 6, 1), (1, 5, 7, 1), (1, 5, 8, -1), (1, 5, 10, 1), (1, 5, 12, -1),
    (1, 5, 13, -1), (1, 7, 10, -1), (1, 7, 13, 1), (1, 8, 10, 1), (2, 2, 6, -1),
    (2, 3, 6, 1), (2, 4, 6, 1), (2, 5, 6, -1), (2, 6, 6, 1), (2, 6, 7, 1),
    (2, 6, 8, -1), (2, 6, 10, 1), (2, 6, 13, -1), (2, 8, 13, 1), (2, 9, 11, -1),
    (3, 4, 5, -1), (3, 5, 13, 1), (3, 6, 10, -1), (3, 7, 13, -1), (3, 9, 10, 1),
    (4, 5, 8, 1), (4, 6, 7, -1), (4, 7, 11, 1), (4, 8, 10, -1),
)
HESSIAN = tuple((i, j, k, c) for u, v, w, c in CUBIC for i, j, k in permutations((u, v, w)))


def code(p):
    return ''.join(str(column + 1) for column in p)


def block(rows, columns):
    return tuple(int({p[row] for row in rows} == set(columns)) for p in PERMS)


def contact_data():
    # The first fields are row and column sets. The last field selects a table row.
    return {
        '1342': ((0,), (0,), 'singleton'),
        '2143': ((0, 1), (0, 1), 'principal'),
        '2341': ((0, 1), (1, 2), 'first'),
        '2413': ((0, 2), (0, 1), 'second'),
        '2431': ((2,), (2,), 'singleton'),
        '3124': ((3,), (3,), 'singleton'),
        '3142': ((0, 2), (2, 3), 'second'),
        '3421': ((0, 3), (0, 2), 'other'),
        '4123': ((0, 1), (0, 3), 'first'),
        '4213': ((1,), (1,), 'singleton'),
        '4312': ((0, 3), (1, 3), 'other'),
    }


def coordinates(vector):
    return tuple(vector[i] for i in BASIS)


def hessian(vector):
    matrix = [[0] * 14 for _ in BASIS]
    for i, j, k, c in HESSIAN:
        matrix[i][j] += c * vector[k]
    return matrix


def verify_spectral_derivatives():
    monomials = []
    for i in BASIS:
        a, b, c, _ = PERMS[i]
        # Variables 4 and 5 are the two functional coefficients.
        monomials.append(((a, 4), (a, b, 4), (a, c, 5), (a, b, c, 5)))
    derivatives = [Counter() for _ in BASIS]
    for i, j, k, coefficient in HESSIAN:
        for left, right in product(monomials[j], monomials[k]):
            derivatives[i][tuple(sorted(left + right))] += coefficient
    check(all(not any(row.values()) for row in derivatives), 'A spectral gradient does not vanish')


def verify_contacts():
    e = tuple(exceptional_value(p, -1) for p in PERMS)
    left = block((0, 2), (0, 2))
    right = block((0, 3), (0, 3))
    base = {e, left, right}
    contact = {i for i in range(24) if not any(ray[i] for ray in base)}
    data = contact_data()
    check({code(PERMS[i]) for i in contact} == data.keys(), 'Incorrect original contact set')
    rays = SINGLETONS | PAIR_EVENTS | exceptional_rays()
    check(extreme_rays() == rays, 'Incorrect ray list for the block span')
    cases = []
    for removed in sorted(contact):
        name = code(PERMS[removed])
        rows, columns, case = data[name]
        extra = block(rows, columns)
        allowed = {ray for ray in rays if all(not ray[i] for i in contact - {removed})}
        check(extra not in base and extra[removed] == 1 and allowed == base | {extra},
              f'Incorrect extension at {name}')
        cases.append((name, case, coordinates(extra)))
    return coordinates(e), coordinates(left), coordinates(right), cases


def determinant(matrix):
    """Integer Bareiss elimination, including singular matrices."""
    rows = [list(row) for row in matrix]
    n = len(rows)
    previous, sign = 1, 1
    for i in range(n - 1):
        if rows[i][i] == 0:
            pivot_row = next((j for j in range(i + 1, n) if rows[j][i]), None)
            if pivot_row is None:
                return 0
            rows[i], rows[pivot_row] = rows[pivot_row], rows[i]
            sign = -sign
        first = rows[i]
        pivot = first[i]
        for row in rows[i + 1:]:
            multiplier = row[i]
            for j in range(i + 1, n):
                value, remainder = divmod(pivot * row[j] - multiplier * first[j], previous)
                check(remainder == 0, 'Inexact Bareiss division')
                row[j] = value
            row[i] = 0
        previous = pivot
    return sign * rows[-1][-1]


def factors(case, a, b, d):
    """Return Q, P and N for the identities F=t Q+P and det H|_{t=-P/Q}=N/Q²."""
    if case == 'singleton':
        numerator = -4 * (a+1)**2 * (b+1)**2 * (d+1)**4 * (a*b-d-1)**2
        return a*b+1, d+1, numerator
    if case == 'principal':
        factor = 2*a*b*d - a*b - a*d - b*d + 1
        numerator = -4 * (a+1)**2 * (b+1)**2 * (d+1)**2 * factor**2
        return 1+a*b+a*d+b*d, 1+a*b*d, numerator
    if case == 'second':
        a, b = b, a
        case = 'first'
    if case == 'first':
        factor = (a+d+1) * (a*b-1) - a*(a+1)*d
        numerator = -4 * (b+1)**2 * (d+1)**2 * factor**2
        return a*b-a*d+d+1, d+1, numerator
    check(case == 'other', 'Unknown determinant identity')
    numerator = -4 * (a+1)**2 * (b+1)**2 * (d+1)**4 * (a*b-1)**2
    return a*b+d+1, d+1, numerator


def verify_cubic(case, e, left, right, extra):
    # The two sides have degree at most three in each of the four parameters.
    for t, a, b, d in product(range(4), repeat=4):
        x = tuple(t + u + a*v + b*w + d*z for u, v, w, z in zip(e, left, right, extra))
        q, p, _ = factors(case, a, b, d)
        check(sum(c * x[i] * x[j] * x[k] for i, j, k, c in CUBIC) == t*q+p,
              'Incorrect cubic restriction')


def verify_determinants(case, h_one, h_e, h_left, h_right, h_extra):
    # Each of the four coefficient matrices has rank four. After eliminating
    # t the difference Q^4 det H - Q^2 N has individual degrees at most eight.
    for a, b, d in product(range(10, 19), range(10, 19), range(9)):
        q, p, n = factors(case, a, b, d)
        check(q > 0, 'Cubic denominator vanished on the interpolation grid')
        matrix = [
            [q * (u + a*v + b*w + d*z) - p*x for x, u, v, w, z in zip(ho, he, hl, hr, hd)]
            for ho, he, hl, hr, hd in zip(h_one, h_e, h_left, h_right, h_extra)
        ]
        # This avoids fractions when evaluating Q^4 det H = Q^2 N.
        check(determinant(matrix) == q**12 * n, 'Incorrect Hessian determinant')


def verify():
    verify_spectral_derivatives()
    e, left, right, cases = verify_contacts()
    h_one, h_e, h_left, h_right = map(hessian, ((1,) * 14, e, left, right))
    for matrix in (h_one, h_left, h_right):
        check(len(row_reduce(matrix)[1]) == 4, 'Incorrect coefficient-matrix rank')
    for name, case, extra in cases:
        h_extra = hessian(extra)
        check(len(row_reduce(h_extra)[1]) == 4, 'Incorrect rank of the additional block matrix')
        verify_cubic(case, e, left, right, extra)
        verify_determinants(case, h_one, h_e, h_left, h_right, h_extra)
        print(f'{name}: exact restriction and determinant verified.')
    print('Fourteen spectral gradients and all eleven deleted-contact cases verified.')


if __name__ == '__main__':
    verify()
