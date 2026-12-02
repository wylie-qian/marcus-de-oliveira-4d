"""Check the bounded singleton box and the radial inertia reference points."""

from fractions import Fraction

from HoldenFiveCycles import add, combined_pencil, evaluate, monomials, multiply, scale
from HoldenTangent import positive_coefficients, section
from HoldenTriples import block_directions
from HoldenTwoPrincipalCycles import substitute
from IsoclinicGlobal import CONTACTS, require
from IsoclinicGlobalClassical import SCALE, certificate_data


AXES = (3, 4, 5, 8, 9, 11)


def negative_index(matrix):
    """Count negative pivots under rational symmetric elimination."""
    negative = 0
    while matrix:
        pivot = next((i for i, row in enumerate(matrix) if row[i]), None)
        require(pivot is not None, "Expected a nonzero Schur pivot at the reference")
        remaining = [i for i in range(len(matrix)) if i != pivot]
        diagonal = matrix[pivot][pivot]
        negative += diagonal < 0
        matrix = [[matrix[i][j] - matrix[i][pivot]*matrix[pivot][j]/diagonal
                   for j in remaining] for i in remaining]
    return negative


def height_pencil(pencils, shift, k, p, point):
    m = Fraction(evaluate(p, point), evaluate(k, point))
    pencil = combined_pencil(pencils, point)
    return [[m*x-y for x, y in zip(a, b)] for a, b in zip(shift, pencil)]


def verify():
    require(tuple(CONTACTS[i] for i in AXES) == ("1423", "3241", "4132", "2413", "4312", "2341"),
            "Incorrect singleton and crossed contact labels")
    indices, vectors, pencils, shift, _ = certificate_data()
    vectors, pencils = block_directions(indices, vectors, pencils)
    local_vectors = [vectors[0]] + [vectors[i+1] for i in AXES]
    local_pencils = [pencils[0]] + [pencils[i+1] for i in AXES]
    k, p, q = section(local_vectors, local_pencils, shift)
    require(k == monomials("abcdef", "1 d e f de df ef") and positive_coefficients(p),
            "Incorrect quadratic and cubic height restrictions")

    require(max(sum(index[3:]) for index in q) == 5, "Incorrect radial degree")
    q0 = {index: value for index, value in q.items() if not any(index[3:])}
    singleton_product = monomials("abcdef", "1 a b c ab ac bc abc")
    require(q0 == multiply(multiply(singleton_product, singleton_product), singleton_product),
            "Incorrect constant coefficient on a crossing ray")
    leading = {index: value for index, value in q.items() if sum(index[3:]) == 5}
    triangle = add(monomials("abcdef", "aa bb cc"), scale(monomials("abcdef", "ab ac bc"), -2))
    require(leading == multiply(triangle, monomials("abcdef", "ddeef ddeff deeff")),
            "Incorrect leading coefficient on a crossing ray")

    bounded = q
    one = monomials("abcdef", "1")
    for axis, variable in enumerate("abc"):
        require(max(index[axis] for index in bounded) == 3, "Incorrect singleton denominator degree")
        coordinate = monomials("abcdef", variable)
        bounded = substitute(bounded, axis, coordinate, add(one, coordinate))
    for degree in range(5):
        piece = {index: value for index, value in bounded.items() if sum(index[3:]) == degree}
        require(positive_coefficients(piece) and any(index[:3] == (3, 3, 3) for index in piece),
                "Expected positive radial coefficients on the closed singleton box")

    divisors = [SCALE] + [2] * 6
    require(all(value % divisor == 0 for divisor, pencil in zip(divisors, local_pencils)
                for row in pencil for value in row), "Expected integral undoubled pencils")
    local_pencils = [[[value//divisor for value in row] for row in pencil]
                     for divisor, pencil in zip(divisors, local_pencils)]
    origin = (0,) * 6
    endpoint = (Fraction(1, 2),) * 3 + (14,) * 3
    require(evaluate(q, endpoint) < 0 and evaluate(triangle, endpoint) < 0,
            "The endpoint must be beyond the unique positive root")
    require(negative_index(height_pencil(local_pencils, shift, k, p, origin)) == 7 and
            negative_index(height_pencil(local_pencils, shift, k, p, endpoint)) == 5,
            "Incorrect reference indices for the two ends of a crossing ray")
    print("Verified the radial leading coefficient, closed singleton box, and exact endpoint indices.")


if __name__ == "__main__":
    verify()
