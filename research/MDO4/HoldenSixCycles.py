"""Exact height-pencil identities on all six four-cycle axes."""

from fractions import Fraction
from math import comb, factorial, prod

from BlockCone import row_reduce
from HoldenFiveCycles import add, combine, combined_pencil, evaluate, monomials, multiply, scale
from HoldenTriples import block_directions
from IsoclinicGlobal import CONTACTS, dot, matrix_product, require
from IsoclinicGlobalClassical import (
    DEGREE, SCALE, certificate_data, determinant, lattice, matching_polynomial_value, quadratic,
)


def restriction_polynomials():
    k = monomials("abcdef", "1 a b c d e f ac ad ae af bc bd be bf ce cf de df")
    positive_triples = monomials("abcdef", "ace adf bcf bde")
    p = add(
        k,
        positive_triples,
        monomials("abcdef", "ab cd ef abc abd abe abf acd aef bcd bef cde cdf cef def"),
    )
    delta = add(positive_triples, scale(monomials("abcdef", "acf ade bce bdf"), -1))
    e5 = monomials("abcdef", "abcde abcdf abcef abdef acdef bcdef")
    e6 = monomials("abcdef", "abcdef")
    sum_products = add(scale(e5, 4), scale(e6, 16))
    q = add(multiply(p, add(p, scale(sum_products, -1))), scale(multiply(e6, k), 4))
    return k, p, q, e6, delta, positive_triples, sum_products


def interpolate(samples, degree, offset):
    """Recover ordinary powers from the shifted total-degree grid."""
    def transform(data, axis, entry, lower):
        result = {}
        for powers in data:
            power = powers[axis]
            bound = degree - (sum(powers) - power)
            terms = range(power + 1) if lower else range(power, bound + 1)
            prefix, suffix = powers[:axis], powers[axis + 1:]
            result[powers] = sum(entry(power, j) * data[prefix + (j,) + suffix] for j in terms)
        return result

    for axis in range(6):
        samples = transform(samples, axis, lambda k, j: (-1)**(k-j) * comb(k, j), True)
    falling = [(1,)]
    for j in range(degree):
        row = falling[-1]
        falling.append(tuple(a - (j + offset)*b for a, b in zip((0,) + row, row + (0,))))
    fac = factorial(degree)
    table = [[falling[j][i] * (fac // factorial(j)) if i <= j else 0 for j in range(degree + 1)]
             for i in range(degree + 1)]
    for axis in range(6):
        samples = transform(samples, axis, lambda i, j: table[i][j], False)
    denominator = fac**6
    require(all(value % denominator == 0 for value in samples.values()),
            "Expected integer coefficients after interpolation")
    return {powers: value // denominator for powers, value in samples.items() if value}


def kernel_basis(matrix):
    reduced, pivots = row_reduce(matrix)
    basis = []
    for j in range(len(matrix)):
        if j not in pivots:
            vector = [Fraction(i == j) for i in range(len(matrix))]
            for i, pivot in enumerate(pivots):
                vector[pivot] = -reduced[i][j]
            basis.append(vector)
    return basis, pivots


def height_basis(shift):
    kernel, pivots = kernel_basis(shift)
    require(len(kernel) == 10, "Expected a rank-four constant Hessian")
    require(all(value.denominator == 1 for vector in kernel for value in vector),
            "Expected an integral kernel basis")
    require(all(sum(row) == 0 for row in shift), "The constant vector must lie in the kernel")
    basis = [[int(value) for value in vector] for vector in kernel[:9]]
    basis += [[1] * 14] + [[int(i == j) for i in range(14)] for j in pivots]
    require(abs(determinant([list(row) for row in zip(*basis)])) == 1,
            "Expected a unimodular change of basis")
    require(determinant([[shift[i][j] for j in pivots] for i in pivots]) == 1,
            "Incorrect determinant of the nonsingular part of the constant Hessian")
    return basis[:9]


def verify_matching_grid(vectors, pencils, shift, k, p, q):
    require(Fraction(2*DEGREE, SCALE) < Fraction(1, 16), "Expected the positive reference branch")

    def scaled(polynomial, degree):
        return {index: value * SCALE**(degree - sum(index)) * 2**sum(index)
                for index, value in polynomial.items()}

    k, p, q = scaled(k, 2), scaled(p, 3), scaled(q, DEGREE)
    for point in lattice(6, DEGREE):
        vector = combine(vectors, point)
        pencil = combined_pencil(pencils, point)
        require(quadratic(shift, vector) == 2 * evaluate(k, point) and
                quadratic(pencil, vector) == 6 * evaluate(p, point),
                "Incorrect quadratic or cubic restriction")
        require(matching_polynomial_value(vector, pencil, shift) ==
                4 * evaluate(q, point), "Incorrect six-cycle restriction of Q")


def height_coefficients(pencils, shift):
    # An affine kernel on the face f = 0 implies divisibility by f.
    # The four-cycle symmetries give the other five linear factors.
    for point in lattice(5, 2):
        e = point[4]
        vector = [e+1, 0, 0, 0, 0, 0, 0, -e, -e, 0, 0, 0, e+1, 0]
        pencil = combined_pencil(pencils, point + (0,))
        require(all(dot(row, vector) == 0 for row in pencil), "Incorrect kernel on the omitted face")

    constant = {}
    for point in lattice(6, 8):
        weights = tuple(value + 1 for value in point)
        value, rem = divmod(determinant(combined_pencil(pencils, weights)), 4*prod(weights))
        require(rem == 0, "Incorrect constant height quotient")
        constant[point] = value

    # The cubic height coefficient is K times the determinant of this compression.
    basis = height_basis(shift)
    columns = list(zip(*basis))
    compressed = [matrix_product(basis, matrix_product(pencil, columns)) for pencil in pencils]
    cubic = {}
    for point in lattice(6, 9):
        pencil = [combine(rows, point) for rows in zip(*compressed)]
        value, rem = divmod(determinant(pencil), 2)
        require(rem == 0, "Incorrect cubic height quotient")
        cubic[point] = value
    return interpolate(constant, 8, 1), interpolate(cubic, 9, 0)


def verify_reference_kernel(pencils, shift, k, p, q):
    point = (1,) * 6
    require(evaluate(q, point) == 0 and evaluate(k, point) == 19 and evaluate(p, point) == 38,
            "Incorrect equal-coefficient candidate")
    matrix = combined_pencil(pencils, point)
    hessian = [[2*x-y for x, y in zip(a, b)] for a, b in zip(shift, matrix)]
    basis, _ = kernel_basis(hessian)
    form = [[dot(a, [dot(row, b) for row in shift]) for b in basis] for a in basis]
    require(form == [[-2, -1], [-1, -2]], "Expected the negative definite reference form")


def verify():
    require(CONTACTS[7:13] == ("3142", "2413", "4312", "3421", "2341", "4123"),
            "Incorrect four-cycle coordinates")
    indices, directions, pencils, shift, actions = certificate_data()
    require({action[12] for action in actions} == set(range(7, 13)),
            "Expected all omitted four-cycles to be equivalent")
    vectors, pencils = block_directions(indices, directions, pencils)
    vectors, pencils = [vectors[0]] + vectors[8:14], [pencils[0]] + pencils[8:14]
    k, p, q, e6, delta, positive_triples, sum_products = restriction_polynomials()
    verify_matching_grid(vectors, pencils, shift, k, p, q)

    scales = [SCALE] + [2] * 6
    require(all(value % divisor == 0 for divisor, pencil in zip(scales, pencils)
                for row in pencil for value in row), "Expected integral undoubled pencils")
    pencils = [[[value // divisor for value in row] for row in pencil]
               for divisor, pencil in zip(scales, pencils)]
    d, s = height_coefficients(pencils, shift)
    one = monomials("abcdef", "1")
    require(add(multiply(k, d), scale(multiply(p, s), 4)) ==
            scale(add(multiply(add(p, scale(one, -1)), q),
                      multiply(multiply(p, delta), add(sum_products, scale(p, -1)))), 4),
            "Incorrect height coefficient identity")
    residual = add(d, scale(multiply(p, positive_triples), -4))
    require(residual.get((0,) * 6) == 4 and all(value > 0 for value in residual.values()),
            "Incorrect positive coefficient bound for the constant height quotient")
    verify_reference_kernel(pencils, shift, k, p, q)
    print("Verified the six-cycle matching polynomial, height coefficients, and reference kernel.")


if __name__ == "__main__":
    verify()
