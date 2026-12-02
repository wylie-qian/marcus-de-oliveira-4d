"""Check the equal-four-cycle slice and exclude its sole nonnegative Q zero."""

from fractions import Fraction

from IsoclinicGlobal import CONTACTS, FOUR_CYCLES, bracket_coordinates, dot, require
from IsoclinicGlobalClassical import (
    DEGREE, SCALE, certificate_data, determinant, hessian, matching_polynomial_value, quadratic,
)


def add(left, right, scale=1):
    return [a + scale*b for a, b in zip(left, right)]


def polynomial(t):
    return 4*(1-t)*(1+2*t)**2*(4*t*t+3*t+1)**3


def verify_line(directions, pencils, shift):
    require(CONTACTS[7:] == FOUR_CYCLES, "Unexpected positions of the six four-cycle axes")
    count = len(FOUR_CYCLES)
    scale = count*SCALE
    require(Fraction(count*2*DEGREE, scale) < Fraction(1, 16),
            "The line interpolation grid must stay in the positive reference component")
    direction = [sum(col) for col in zip(*directions[8:])]
    pencil = [[sum(col) for col in zip(*rows)] for rows in zip(*pencils[8:])]
    for k in range(DEGREE+1):
        vector = add([count*z for z in directions[0]], direction, k)
        matrix = [add([count*z for z in r], s, k) for r, s in zip(pencils[0], pencil)]
        value = matching_polynomial_value(vector, matrix, shift)
        require(value == scale**DEGREE*polynomial(Fraction(2*k, scale)),
                "Incorrect polynomial restriction to the equal-four-cycle line")
    return add([Fraction(z, SCALE) for z in directions[0]],
               [Fraction(z, 2) for z in direction])


def verify_non_spectral(gap, shift):
    _, signs, linear, _ = bracket_coordinates()

    def H(vector):
        return hessian(signs, linear, vector)

    K, C = quadratic(shift, gap), quadratic(H(gap), gap)
    require((K,C) == (38,228), "Incorrect quadratic or cubic at the root")
    scores = [C/(3*K)-z for z in gap]
    require(scores == [0,0,0,-2,2,0,2,2,1,1,-2,1,2,1],
            "Incorrect real score array at the root")
    matrix = H(list(map(int, scores)))
    indices = [i for i in range(14) if i not in (11,13)]
    require(determinant([[matrix[i][j] for j in indices] for i in indices]) == -49152,
            "The Hessian must have rank at least twelve")
    u = [int(i in (6,9,11)) for i in range(14)]
    v = [int(i in (6,8,13))-int(i == 12) for i in range(14)]
    require(all(dot(row,u) == dot(row,v) == 0 for row in matrix),
            "The two independent vectors must span the Hessian kernel")
    Hu, Hv = H(u), H(v)
    require(dot(Hu[1],u) == dot(Hv[1],v) == dot(Hu[1],v)+dot(Hv[1],u) == 0,
            "The quadratic image of the kernel must vanish in coordinate one")
    require(dot(Hu[0],u) == dot(Hv[0],v) == dot(Hu[0],v)+dot(Hv[0],u) == -2,
            "Coordinate zero must be strictly negative on the nonzero real kernel")
    require(dot(matrix[1],scores) == 8, "The real score must violate the kernel equation")


def verify():
    _, directions, pencils, shift, _ = certificate_data()
    gap = verify_line(directions, pencils, shift)
    verify_non_spectral(gap, shift)
    print("Verified the equal-four-cycle polynomial and excluded its sole nonnegative root.")


if __name__ == "__main__":
    verify()
