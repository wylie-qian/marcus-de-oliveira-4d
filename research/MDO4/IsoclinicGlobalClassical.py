"""Exact arbitrary-spectrum support certificate for L(1, 4, 4, 4)/7."""

from fractions import Fraction
from functools import lru_cache
from math import comb, factorial, isqrt, lcm, prod

from IsoclinicGlobal import (
    BASIS, CONTACTS, LABELS, PERMS, bracket_coordinates, dot, exceptional_value,
    inverse, matrix_product, parity, replacement, require, row_reduce,
    verify_rotation, verify_separation,
)

DEGREE = 9
SCALE = 300
BUDGET = 158
COSTS = (368,) * 3 + (128,) * 4 + (144,) * 6


def determinant(matrix):
    """Fraction-free elimination over the integers."""
    rows = [row[:] for row in matrix]
    previous, sign = 1, 1
    n = len(rows)
    for i in range(n - 1):
        if not rows[i][i]:
            pivot_row = next((j for j in range(i + 1, n) if rows[j][i]), None)
            if pivot_row is None:
                return 0
            rows[i], rows[pivot_row] = rows[pivot_row], rows[i]
            sign = -sign
        first = rows[i]
        pivot = first[i]
        for row in rows[i + 1:]:
            value = row[i]
            row[i + 1:] = [(pivot * a - value * b) // previous
                            for a, b in zip(row[i + 1:], first[i + 1:])]
            row[i] = 0
        previous = pivot
    return sign * rows[-1][-1]


def lattice(dimension, bound):
    if dimension == 0:
        yield ()
        return
    for power in range(bound + 1):
        for tail in lattice(dimension - 1, bound - power):
            yield (power,) + tail


def hessian(signs, linear, vector):
    values = [dot(row, vector) for row in linear]
    return [[sum(sign * value * row[i] * row[j]
                 for sign, value, row in zip(signs, values, linear))
             for j in range(14)] for i in range(14)]


def quadratic(matrix, vector):
    return sum(x * dot(row, vector) for x, row in zip(vector, matrix))


def verify_positive_quadratic(shift, directions):
    # The first seven directions have costs at least 128, and the last six cost 144.
    reference = [Fraction(x, SCALE) for x in directions[0]]
    columns = [[Fraction(x, 2) for x in v] for v in directions[1:]]
    images = [[dot(row, v) for row in shift] for v in columns]
    require(quadratic(shift, reference) == 2, "Incorrect reference quadratic")
    require([2 * dot(reference, v) for v in images] == [-2] * 7 + [2] * 6,
            "Incorrect linear coefficients of the quadratic")
    for i, a in enumerate(columns):
        for j, b in enumerate(images):
            floor = Fraction(1, 2) if max(i, j) < 7 else 0 if min(i, j) >= 7 else Fraction(-3, 2)
            require(dot(a, b) >= floor, "Incorrect quadratic coefficient bound")
    # If q is the sum of the first seven gaps and f the sum of the last six,
    # the lower bound is (2-q)^2/2 + f*(2-3*q). For q >= 2/3 insert
    # f <= (158-128*q)/144 and complete the square in q.
    a = Fraction(1, 2) + Fraction(3 * 128, 144)
    b = -2 - Fraction(2 * 128 + 3 * BUDGET, 144)
    c = 2 + Fraction(2 * BUDGET, 144)
    require(a > 0 and c - b**2 / (4 * a) == Fraction(16343, 65664),
            "Incorrect positive quadratic lower bound")


def transforms(observations, indices, directions, pencils):
    indices_by_permutation = {p: i for i, p in enumerate(PERMS)}
    reference = [exceptional_value(p, 1) for p in PERMS]
    acts = []
    for p in PERMS:
        inverse_p = [p.index(i) for i in LABELS]
        moved = [indices_by_permutation[tuple(p[q[inverse_p[i]]] for i in LABELS)] for q in PERMS]
        if any(reference[i] != reference[j] for i, j in enumerate(moved)):
            continue
        action = tuple(indices.index(moved[i]) - 1 for i in indices[1:])
        require(sorted(action) == list(range(13)), "The symmetry must permute the contact gaps")
        change = [observations[moved[i]] for i in BASIS]
        require(abs(determinant(change)) == 1, "The coordinate change must be unimodular")
        require(all(dot(row, [1] * 14) == 1 for row in change),
                "The coordinate change must preserve the constant vector")
        for i, vector in enumerate(directions):
            target = 0 if i == 0 else 1 + action.index(i - 1)
            require([dot(row, vector) for row in change] == directions[target],
                    "Incorrect coordinate action")
            conjugate = matrix_product(list(map(list, zip(*change))),
                                       matrix_product(pencils[target], change))
            require(conjugate == pencils[i], "Incorrect Hessian congruence")
        acts.append(action)
    require(len(acts) == 12, "Expected the twelve symmetries of the gap data")
    return acts


def apply_coefficient_transform(polynomial, axis, coefficient, lower_terms):
    result = {}
    for powers in polynomial:
        degree = powers[axis]
        ceiling = DEGREE - (sum(powers) - degree)
        terms = range(degree + 1) if lower_terms else range(degree, ceiling + 1)
        prefix, suffix = powers[:axis], powers[axis + 1:]
        result[powers] = sum(coefficient(degree, j) * polynomial[prefix + (j,) + suffix]
                             for j in terms)
    return result


def falling_factorial_coefficients():
    rows = [(1,)]
    for i in range(DEGREE):
        previous = rows[-1]
        rows.append(tuple(a - i * b for a, b in zip((0,) + previous, previous + (0,))))
    return rows


def matching_polynomial_value(vector, pencil, shift):
    """Evaluate Q exactly at an integral sample in the positive reference component."""
    square = quadratic(shift, vector)
    cubic = quadratic(pencil, vector)
    require(square > 0, "The quadratic scale must be positive")
    matrix = [[cubic * a - 3 * square * b for a, b in zip(r, s)]
              for r, s in zip(shift, pencil)]
    discriminant = -determinant(matrix)
    require(discriminant > 0, "The reference component must be nonsingular")
    root = isqrt(discriminant)
    value, remainder = divmod(root, 3**7 * square**6)
    require(root**2 == discriminant and remainder == 0, "Incorrect exact square root")
    return value


def interpolate_monomials(directions, pencils, shift, actions):
    @lru_cache(maxsize=None)
    def sample(powers):
        chosen = [(0, 1)] + [(i + 1, power) for i, power in enumerate(powers) if power]
        vector = [sum(power * directions[i][j] for i, power in chosen) for j in range(14)]
        pencil = [[sum(power * pencils[i][j][k] for i, power in chosen) for k in range(14)]
                  for j in range(14)]
        return matching_polynomial_value(vector, pencil, shift)

    require(Fraction(2 * DEGREE, SCALE) < Fraction(1, 16),
            "The interpolation grid must stay in the reference component")
    data = {powers: sample(min(tuple(powers[i] for i in action) for action in actions))
            for powers in lattice(13, DEGREE)}
    require(len(data) == comb(22, 9), "Incomplete degree-nine interpolation grid")
    require(data[(0,) * 13] == 4 * SCALE**DEGREE, "Incorrect sign or scale at the reference")

    # Multivariate Newton interpolation in the integer grid coordinates.
    for i in range(13):
        data = apply_coefficient_transform(data, i, lambda k, j: (-1)**(k-j) * comb(k, j), True)

    # Convert the Newton factors to ordinary powers of the grid coordinates.
    # The coefficients share a positive multiplier clearing their factorials.
    coeffs = falling_factorial_coefficients()
    fac = factorial(DEGREE)
    table = [[coeffs[j][k] * (fac // factorial(j)) if k <= j else 0
              for j in range(DEGREE + 1)] for k in range(DEGREE + 1)]
    for i in range(13):
        data = apply_coefficient_transform(data, i, lambda k, j: table[k][j], False)
    return data


def monomial_to_bernstein(data):
    for i in range(13):
        data = apply_coefficient_transform(data, i, comb, True)
    return data


def simplex_bernstein_minimum(monomials, radii):
    """Minimum normalized coefficient on a simplex with these contact radii."""
    require(len(radii) == 13, "Expected one radius per contact")
    scales = [Fraction(SCALE, 2) * radius for radius in radii]
    denom = lcm(*(r.denominator for r in scales))
    powers_of_scales = [[int(r * denom)**k for k in range(DEGREE + 1)] for r in scales]
    # Homogenize to degree nine by the sum of the fourteen barycentric coordinates.
    # In the Bernstein basis monomials contribute scaled binomial coefficients.
    data = {powers: value * denom**(DEGREE-sum(powers)) * factorial(DEGREE-sum(powers)) *
            prod(factorial(p) * factors[p] for p, factors in zip(powers, powers_of_scales))
            for powers, value in monomials.items()}
    denominator = SCALE**DEGREE * denom**DEGREE * factorial(DEGREE)**14
    return Fraction(min(monomial_to_bernstein(data).values()), denominator)


def verify_classical_bernstein(monomials):
    minimum = simplex_bernstein_minimum(monomials, tuple(Fraction(BUDGET, c) for c in COSTS))
    edge = Fraction(BUDGET, 128)
    edge_cubic = 3 * (2-edge)**2 / 2 * (1+edge/2)
    require(minimum == edge_cubic**3 / 54 and minimum > 0,
            "The degree-nine Bernstein coefficients must have a strict positive lower bound")
    print(f"Verified {len(monomials):,} positive Bernstein coefficients. Exact minimum {minimum}.")


def certificate_data():
    _, signs, linear, observations = coordinates = bracket_coordinates()
    verify_separation(*coordinates)
    verify_rotation()
    names = ["".join(str(i+1) for i in p) for p in PERMS]
    indices = [0] + [names.index(s) for s in CONTACTS]
    values = [exceptional_value(PERMS[i], 1) for i in BASIS]
    recovery = inverse([observations[i] for i in indices])
    directions = [[SCALE * x for x in values]]
    for i in range(1, 14):
        column = [2 * row[i] for row in recovery]
        require(all(x.denominator == 1 for x in column), "The scaled directions must be integral")
        directions.append(list(map(int, column)))
    pencils = [hessian(signs, linear, z) for z in directions]
    shift = hessian(signs, linear, [1] * 14)
    require(len(row_reduce(shift)[1]) == 4 and all(sum(row) == 0 for row in shift),
            "The constant Hessian must have rank four and annihilate the constant vector")
    verify_positive_quadratic(shift, directions)
    actions = transforms(observations, indices, directions, pencils)
    return indices, directions, pencils, shift, actions


def verify_classical_weights(indices):
    matrix = ((1, 4, 4, 4), (-4, 1, -4, 4), (-4, 4, 1, -4), (-4, -4, 4, 1))
    require(all(dot(a, b) == 49 * int(i == j) for i, a in enumerate(matrix)
                for j, b in enumerate(matrix)), "The normalized rotation must be orthogonal")
    weights = [parity(p) * prod(matrix[i][p[i]] for i in LABELS) for p in PERMS]
    require(sum(weights) == 7**4, "The normalized rotation must have determinant one")
    prescribed = {0: -79, **dict(zip(indices[1:], COSTS))}
    require(replacement(weights) == [prescribed.get(i, 0) for i in range(24)],
            "Incorrect classical replacement weights")
    require(dot(weights, [exceptional_value(p, 1) for p in PERMS]) == -158,
            "Incorrect common-law obstruction at the classical rotation")


def verify():
    indices, *data = certificate_data()
    verify_classical_weights(indices)
    verify_classical_bernstein(interpolate_monomials(*data))


if __name__ == "__main__":
    verify()
