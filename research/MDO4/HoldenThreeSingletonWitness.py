"""Reconstruct a rank-two complex score on the three-singleton residual class."""

from fractions import Fraction
from functools import reduce
from itertools import combinations
from math import isqrt

from BlockCone import row_reduce
from HoldenSixCycles import kernel_basis
from HoldenThreeSingletonCycles import AXES
from HoldenTriples import BLOCKS, transpose_action
from IsoclinicGlobal import BASIS, LABELS, PERMS, bracket_coordinates, dot, exceptional_value, require
from IsoclinicGlobalClassical import certificate_data, hessian, quadratic


POINT = (1, 3, 3, Fraction(41, 5), 1, 1)


class QuarticArithmetic:
    """Arithmetic evaluated at the imaginary root of r⁴ − b r² + c."""

    one = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))

    def __init__(self, b, c):
        self.b = b
        self.c = c

    def multiply(self, left, right):
        result = [Fraction(0)] * 7
        for i, x in enumerate(left):
            for j, y in enumerate(right):
                result[i+j] += x*y
        for i in range(6, 3, -1):
            result[i-2] += self.b*result[i]
            result[i-4] -= self.c*result[i]
        return tuple(result[:4])

    def product(self, values):
        return reduce(self.multiply, values, self.one)

    def quotient(self, numerator, denominator):
        columns = [self.multiply(denominator, tuple(int(i == j) for i in range(4))) for j in range(4)]
        equations = [list(row) + [value] for row, value in zip(zip(*columns), numerator)]
        reduced, pivots = row_reduce(equations)
        require(pivots == list(range(4)), "Expected an invertible permutation product")
        return tuple(row[4] for row in reduced)


def spectral_products(gap, signs, linear):
    pencil = hessian(signs, linear, gap)
    shift = hessian(signs, linear, [1] * 14)
    k, c = quadratic(shift, gap), quadratic(pencil, gap)
    height = Fraction(c, 3*k)
    require(height == Fraction(369, 143), "Incorrect witness maximum")
    real = [height-value for value in gap]
    matrix = hessian(signs, linear, real)
    basis, _ = kernel_basis(matrix)
    require(len(basis) == 2, "Expected two free imaginary coordinates")
    u, v = basis
    hu, hv = hessian(signs, linear, u), hessian(signs, linear, v)
    equations = [[dot(x, u), 2*dot(x, v), dot(y, v), dot(hr, real)]
                 for x, y, hr in zip(hu, hv, matrix)]
    reduced, pivots = row_reduce(equations)
    require(pivots == [0, 1], "Incorrect elimination of the matching quadrics")

    # If W is the second free coordinate squared, the equations give
    # U = alpha + beta W and V = gamma + delta W for the first square and the product.
    alpha, beta = reduced[0][3], -reduced[0][2]
    gamma, delta = reduced[1][3], -reduced[1][2]
    lead = beta - delta**2
    require(lead > 0 and gamma != 0, "Expected a unique positive root for the second square")
    b, c = (alpha-2*gamma*delta)/lead, -(gamma**2)/lead
    discriminant = b*b-4*c
    require(isqrt(discriminant.numerator)**2 != discriminant.numerator or
            isqrt(discriminant.denominator)**2 != discriminant.denominator,
            "Expected the positive square to generate a real quadratic field")
    arithmetic = QuarticArithmetic(b, c)
    # W² + bW + c = 0 and c < 0. At its positive root r = i sqrt(W),
    # the imaginary shift is r[v + (delta + gamma/W)u].
    complex_basis = [(h, y+(delta-gamma*b/c)*x, 0, gamma*x/c)
                     for h, x, y in zip(real, u, v)]
    return height, complex_basis, arithmetic


def reconstruct(products, arithmetic):
    by_permutation = dict(zip(PERMS, products))
    matrix = [[arithmetic.one for _ in LABELS] for _ in LABELS]
    for i in LABELS[1:]:
        for j in LABELS[1:]:
            first = next(p for p in PERMS if p[0] == 0 and p[i] == j)
            second = list(first)
            second[0], second[i] = second[i], second[0]
            matrix[i][j] = arithmetic.quotient(by_permutation[first], by_permutation[tuple(second)])

    # With the first row and column one, the rank drops by one on subtracting them.
    residual = [[tuple(x-y for x, y in zip(matrix[i][j], arithmetic.one))
                 for j in LABELS[1:]] for i in LABELS[1:]]
    require(any(any(value) for row in residual for value in row), "Expected rank at least two")
    for i, j in combinations(range(3), 2):
        for k, l in combinations(range(3), 2):
            require(arithmetic.multiply(residual[i][k], residual[j][l]) ==
                    arithmetic.multiply(residual[i][l], residual[j][k]), "Incorrect rank-two reconstruction")

    identity = tuple(LABELS)
    diagonal = arithmetic.product(matrix[i][i] for i in LABELS)
    factor = arithmetic.quotient(by_permutation[identity], diagonal)
    matrix[0] = [arithmetic.multiply(factor, value) for value in matrix[0]]
    require(all(arithmetic.product(matrix[i][p[i]] for i in LABELS) == by_permutation[p]
                for p in PERMS), "The reconstructed matrix must have all twenty-four products")
    return matrix


def gaps(point):
    return [exceptional_value(p, 1) +
            sum(value for value, axis in zip(point, AXES)
                if {p[i] for i in BLOCKS[axis][0]} == set(BLOCKS[axis][1])) for p in PERMS]


def verify():
    _, signs, linear, observations = bracket_coordinates()
    full_gap = gaps(POINT)
    height, coordinates, arithmetic = spectral_products([full_gap[i] for i in BASIS], signs, linear)
    products = [tuple(dot(row, column) for column in zip(*coordinates)) for row in observations]
    require(all(value[0] == height-gap and value[0] and not value[2]
                for value, gap in zip(products, full_gap)), "Incorrect nonzero real score products")
    matrix = reconstruct(products, arithmetic)
    contacts = tuple("".join(str(i+1) for i in p) for p, gap in zip(PERMS, full_gap) if gap == 0)
    require(min(full_gap) == 0 and contacts == ("2143", "2314", "3142", "3412", "3421", "4123", "4321"),
            "Incorrect seven maximizing permutations")

    root = Fraction(160, 87)
    shifted_gap = gaps(POINT[:3] + tuple(root*x for x in POINT[3:]))
    vector = [shifted_gap[i] for i in BASIS]
    pencil = hessian(signs, linear, vector)
    shift = hessian(signs, linear, [1] * 14)
    height2 = Fraction(quadratic(pencil, vector), 3*quadratic(shift, vector))
    other_hessian = hessian(signs, linear, [height2-x for x in vector])
    require(bool(kernel_basis(other_hessian)[0]), "The crossing ray must have another matching root")

    indices, vectors, pencils, shift, actions = certificate_data()
    mirror = transpose_action(indices, vectors, pencils, shift)
    actions = actions + [tuple(mirror[i] for i in action) for action in actions]
    require(any({action[i] for i in (4, 5, 8)} == {3, 4, 9} for action in actions),
            "Expected the two-singleton and one-crossed-pair budget")
    _, b, c, d, _, _ = POINT
    require((1+b)*(1+c)+d*(1-b*c) == Fraction(-248, 5) and
            Fraction(1, 1+b)+Fraction(1, 1+c)+Fraction(1, d) == Fraction(51, 82),
            "The witness must lie outside the strict unitary budget")
    print("Verified a rank-two complex matrix with the seven stated maxima and the exact budget exclusion.")
    return matrix, (arithmetic.b, arithmetic.c)


if __name__ == "__main__":
    verify()
