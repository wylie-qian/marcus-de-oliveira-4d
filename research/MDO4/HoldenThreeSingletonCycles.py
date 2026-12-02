"""Check the singleton product region and the radial inertia reference points."""

from collections import Counter
from fractions import Fraction
from itertools import permutations

from HoldenFiveCycles import add, combined_pencil, evaluate, monomials, multiply, scale
from HoldenTangent import positive_coefficients, section
from HoldenTriples import block_directions, transpose_action
from HoldenTwoPrincipalCycles import powers, substitute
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


def project_one_large_product(polynomial):
    """Apply the CCF cap when ab > 1 >= ac, bc and a >= b."""
    one = monomials("abcdef", "1")
    avar, bvar, cvar, evar = [monomials("abcdef", x) for x in "abce"]
    actual_a = add(one, avar)
    b_denominator = multiply(actual_a, add(one, bvar))
    c_denominator = multiply(actual_a, add(one, cvar))
    e_numerator = multiply(multiply(add(one, actual_a), add(one, multiply(actual_a, bvar))), evar)
    e_denominator = multiply(multiply(actual_a, monomials("abcdef", "ab")), add(one, evar))
    substitutions = (
        (0, actual_a, one),
        (1, add(one, multiply(multiply(actual_a, actual_a), bvar)), b_denominator),
        (2, cvar, c_denominator),
        (4, e_numerator, e_denominator),
    )
    factors = []
    degrees = []
    for axis, numerator, denominator in substitutions:
        degree = max(index[axis] for index in polynomial)
        degrees.append(degree)
        upper, lower = powers(numerator, degree), powers(denominator, degree)
        factors.append([multiply(upper[j], lower[degree-j]) for j in range(degree+1)])

    result = Counter()
    for index, value in polynomial.items():
        transformed = {(0, 0, 0, index[3], 0, index[5]): value}
        for (axis, _, _), family in zip(substitutions, factors):
            transformed = multiply(transformed, family[index[axis]])
        result.update(transformed)
    return {index: value for index, value in result.items() if value}, degrees[1]+degrees[3], degrees[2]


def verify_projected_region(q, triangle, endpoint):
    radial = [{index: value for index, value in q.items() if index[3]+index[5] == degree}
              for degree in range(5)]
    require(max(index[3]+index[5] for index in q) == 4, "Incorrect two-crossing radial degree")
    projected, b_degree, c_degree = project_one_large_product(q)
    for degree in range(3):
        piece = {index: value for index, value in projected.items() if index[3]+index[5] == degree}
        require(positive_coefficients(piece) and
                any(index[1:3] == (b_degree, c_degree) and (degree or index[4] == 0) for index in piece),
                "Expected positive lower radial coefficients throughout the CCF projection")

    def coefficient(d, f):
        return {index[:3]+(0, index[4], 0): value for index, value in q.items()
                if (index[3], index[5]) == (d, f)}

    leading = coefficient(2, 2)
    constant = add(multiply(monomials("abcdef", "1 a b ab"), monomials("abcdef", "1 cc")),
                   monomials("abcdef", "c"), scale(monomials("abcdef", "aac bbc"), -1))
    require(leading == add(constant, multiply(monomials("abcdef", "e"), triangle)),
            "Incorrect leading coefficient on the two-crossing ray")
    for d, f in ((2, 1), (1, 2)):
        difference = add(coefficient(d, f), scale(multiply(monomials("abcdef", "1 e"), leading), -1))
        projected, b_degree, c_degree = project_one_large_product(difference)
        require(positive_coefficients(projected) and
                any(index[1:3] == (b_degree, c_degree) for index in projected),
                "Expected the cubic radial coefficients to dominate the leading coefficient")

    direction = endpoint[:3] + (1, endpoint[4], 1)
    require(all(evaluate(row, direction) > 0 for row in radial[:3]) and
            evaluate(radial[4], direction) < 0, "Expected a unique positive root at the second reference")


def verify():
    require(tuple(CONTACTS[i] for i in AXES) == ("1423", "3241", "4132", "2413", "4312", "2341"),
            "Incorrect singleton and crossed contact labels")
    indices, vectors, pencils, shift, actions = certificate_data()
    mirror = transpose_action(indices, vectors, pencils, shift)
    actions = actions + [tuple(mirror[i] for i in action) for action in actions]
    slice_actions = [action for action in actions if tuple(sorted(action[i] for i in AXES)) == AXES]
    require({tuple(action[i] for i in (3, 4, 5)) for action in slice_actions} ==
            set(permutations((3, 4, 5))), "Expected all permutations of the three singleton axes")
    require(any(tuple(action[i] for i in AXES) == (4, 3, 5, 11, 9, 8) for action in slice_actions),
            "Expected the exchange of the two bounded singleton coefficients")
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

    # With a > 1 and ab, ac <= 1, write b and c as fractions of 1/a.
    projected = q
    for axis, variable in ((1, "b"), (2, "c")):
        require(max(index[axis] for index in projected) == 3, "Incorrect projected denominator degree")
        projected = substitute(projected, axis, monomials("abcdef", variable),
                               monomials("abcdef", f"a a{variable}"))
    projected = substitute(projected, 0, monomials("abcdef", "1 a"), one)

    for polynomial, boundary_axes in ((bounded, (0, 1, 2)), (projected, (1, 2))):
        for degree in range(5):
            piece = {index: value for index, value in polynomial.items() if sum(index[3:]) == degree}
            require(positive_coefficients(piece) and
                    any(all(index[axis] == 3 for axis in boundary_axes) for index in piece),
                    "Expected positive radial coefficients up to the projected boundaries")

    divisors = [SCALE] + [2] * 6
    require(all(value % divisor == 0 for divisor, pencil in zip(divisors, local_pencils)
                for row in pencil for value in row), "Expected integral undoubled pencils")
    local_pencils = [[[value//divisor for value in row] for row in pencil]
                     for divisor, pencil in zip(divisors, local_pencils)]
    origin = (0,) * 6
    endpoint = (Fraction(1, 2),) * 3 + (14,) * 3
    verify_projected_region(q, triangle, endpoint)
    require(evaluate(q, endpoint) < 0 and evaluate(triangle, endpoint) < 0,
            "The endpoint must be beyond the unique positive root")
    require(negative_index(height_pencil(local_pencils, shift, k, p, origin)) == 7 and
            negative_index(height_pencil(local_pencils, shift, k, p, endpoint)) == 5,
            "Incorrect reference indices for the two ends of a crossing ray")
    print("Verified two radial exclusions, the singleton product regions, and exact endpoint indices.")


if __name__ == "__main__":
    verify()
