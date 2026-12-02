"""Exact simple-root tests for one principal or singleton axis and five four-cycles."""

from fractions import Fraction
from itertools import combinations
from math import lcm

from HoldenFiveCycles import add, combine, combined_pencil, divide_exact, evaluate, monomials, multiply, scale
from HoldenSixCycles import interpolate
from HoldenTriples import block_directions, transpose_action
from IsoclinicGlobal import CONTACTS, require
from IsoclinicGlobalClassical import (
    DEGREE, SCALE, certificate_data, determinant, lattice, matching_polynomial_value, quadratic,
)


AXES = (
    (3, 7, 8, 9, 10, 11),
    (3, 7, 8, 9, 10, 12),
    (0, 7, 8, 9, 11, 12),
    (0, 7, 8, 9, 10, 11),
)


def positive_coefficients(polynomial):
    return bool(polynomial) and all(value > 0 for value in polynomial.values())


def split(polynomial):
    degree = max(index[0] for index in polynomial)
    return [{index[1:]: value for index, value in polynomial.items() if index[0] == i}
            for i in range(degree+1)]


def section(vectors, pencils, shift):
    require(Fraction(2*DEGREE, SCALE) < Fraction(1, 16), "Expected the positive reference branch")
    values = [{}, {}, {}]
    for point in lattice(6, DEGREE):
        vector = combine(vectors, point)
        pencil = combined_pencil(pencils, point)
        if sum(point) <= 2:
            values[0][point] = quadratic(shift, vector)
        if sum(point) <= 3:
            values[1][point] = quadratic(pencil, vector)
        values[2][point] = matching_polynomial_value(vector, pencil, shift)

    results = []
    for samples, degree, factor in zip(values, (2, 3, DEGREE), (2, 6, 4)):
        polynomials = interpolate(samples, degree, 0)
        result = {}
        for index, value in polynomials.items():
            coefficient, rem = divmod(value*(SCALE//2)**sum(index), factor*SCALE**degree)
            require(rem == 0, "Expected integral ordinary-coordinate coefficients")
            result[index] = coefficient
        results.append(result)
    return results


def verify_height_cut(coefficients, k, slope):
    k0, k1 = split(k)
    require(k1 == scale(slope, -1) and positive_coefficients(add(k0, k1)),
            "Incorrect quadratic height threshold")
    r0, r1, r2 = coefficients
    cleared = add(multiply(multiply(slope, slope), r0), multiply(multiply(slope, k0), r1),
                  multiply(multiply(k0, k0), r2))
    require(positive_coefficients(cleared), "A root must avoid the zero quadratic-height threshold")


def verify_reference(pencils, shift, k, p, q, point, omitted=(11, 13)):
    require(evaluate(q, point) == 0 and evaluate(k, point) != 0, "Expected a nonzero-height candidate")
    height = Fraction(evaluate(p, point), evaluate(k, point))
    keep = [i for i in range(14) if i not in omitted]
    pencil = combined_pencil(pencils, point)
    minor = [[height*shift[i][j]-pencil[i][j] for j in keep] for i in keep]
    denominator = lcm(*(value.denominator for row in minor for value in row))
    require(determinant([[int(value*denominator) for value in row] for row in minor]) < 0,
            "Expected a negative sign for the product of the twelve nonzero eigenvalues")


def verify():
    indices, vectors, pencils, shift, actions = certificate_data()
    mirror = transpose_action(indices, vectors, pencils, shift)
    actions = actions + [tuple(mirror[j] for j in action) for action in actions]
    require(len(set(actions)) == 24, "Expected the full symmetry group fixing the reference")
    covered = {tuple(sorted(action[i] for i in axes)) for axes in AXES for action in actions}
    expected = {(i,) + crossed for i in range(7) for crossed in combinations(range(7, 13), 5)}
    require(covered == expected, "Expected all one-principal and one-singleton five-cycle supports")
    require(tuple(CONTACTS[i] for i in (0, 3, 7, 8, 9, 10, 11, 12)) ==
            ("2143", "1423", "3142", "2413", "4312", "3421", "2341", "4123"),
            "Incorrect contact labels")
    vectors, pencils = block_directions(indices, vectors, pencils)
    e5 = monomials("bcdef", "bcdef")
    for index, axes in enumerate(AXES):
        local_vectors = [vectors[0]] + [vectors[i+1] for i in axes]
        local_pencils = [pencils[0]] + [pencils[i+1] for i in axes]
        k, p, q = section(local_vectors, local_pencils, shift)
        p0 = split(p)[0]
        r0 = add(p0, scale(e5, -4))
        require(positive_coefficients(p0) and max(map(sum, p0)) <= 3 and
                split(q)[0] == multiply(p0, r0), "Incorrect five-cycle boundary polynomial")
        if index < 2:
            require(positive_coefficients(k), "Expected positive quadratic height on the singleton slice")
        if index == 0:
            coefficients = split(q)
            require(len(coefficients) == 4 and all(positive_coefficients(c) for c in coefficients[1:]),
                    "Expected strict increase in the singleton coefficient")
        elif index in (1, 2):
            require(positive_coefficients(p), "Expected a positive cubic factor")
            coefficients = split(divide_exact(q, p))
            r0_found, r1, r2 = coefficients
            require(r0_found == r0 and all(value > 0 for value in add(r1, scale(r0, -1)).values()) and
                    positive_coefficients(r2), "Incorrect monotone quadratic factor")
            if index == 2:
                verify_height_cut(coefficients, k, monomials("bcdef", "d"))
        else:
            coefficients = split(q)
            q0, q1, q2 = coefficients
            require(positive_coefficients(q1) and positive_coefficients(add(q0, q1, q2)),
                    "Expected the quadratic to be positive at unit principal coefficient")
            positive_degrees = {powers[2]+powers[3] for powers, value in q2.items() if value > 0}
            negative_degrees = {powers[2]+powers[3] for powers, value in q2.items() if value < 0}
            require(positive_degrees == {1, 2} and negative_degrees == {3, 4},
                    "Expected a strictly monotone leading coefficient after scaling the pair")
            verify_height_cut(coefficients, k, monomials("bcdef", "d e"))

        scales = [SCALE] + [2] * 6
        require(all(value % divisor == 0 for divisor, pencil in zip(scales, local_pencils)
                    for row in pencil for value in row), "Expected integral undoubled pencils")
        local_pencils = [[[value//divisor for value in row] for row in pencil]
                         for divisor, pencil in zip(scales, local_pencils)]
        point = [0, 2, 2, 2, 2, 2]
        point[3 if index == 2 else 5] = Fraction(5, 3)
        verify_reference(local_pencils, shift, k, p, q, point)
        if index == 3:
            verify_reference(local_pencils, shift, k, p, q, (Fraction(176, 7), 1, 1, 3, 3, 1))
    print("Verified four mixed five-cycle restrictions and their simple-root Hessian references.")
    return AXES


if __name__ == "__main__":
    verify()
