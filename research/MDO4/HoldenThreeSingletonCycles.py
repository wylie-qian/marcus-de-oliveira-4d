"""Exact radial exclusion for three singleton and three four-cycle axes."""

from fractions import Fraction
from itertools import permutations
from math import comb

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


def project_polynomial(polynomial, substitutions):
    """Apply simultaneous rational substitutions and clear positive denominators."""
    factors = []
    degrees = []
    axes = tuple(axis for axis, _, _ in substitutions)
    for axis, numerator, denominator in substitutions:
        degree = max(index[axis] for index in polynomial)
        degrees.append(degree)
        upper, lower = powers(numerator, degree), powers(denominator, degree)
        factors.append([multiply(upper[j], lower[degree-j]) for j in range(degree+1)])

    def expand(terms, depth):
        if depth == len(axes):
            return terms
        axis = axes[depth]
        slices = [{} for _ in factors[depth]]
        for index, value in terms.items():
            slices[index[axis]][index[:axis] + (0,) + index[axis+1:]] = value
        return add(*(multiply(factor, expand(piece, depth+1))
                     for factor, piece in zip(factors[depth], slices) if piece))

    return expand(polynomial, 0), degrees


def product_substitutions(exceeded):
    """Parametrize the exceeded singleton products and their CCF caps."""
    one = monomials("abcdef", "1")
    avar, bvar, cvar, evar, fvar = [monomials("abcdef", x) for x in "abcef"]
    if exceeded == 3:
        dvar = monomials("abcdef", "d")
        actual_b = add(one, bvar)
        actual_a = add(actual_b, avar)
        c_num = add(one, multiply(multiply(actual_b, actual_b), cvar))
        c_den = multiply(actual_b, add(one, cvar))
        pair_numerator = add(c_num, c_den)
        e_num = multiply(multiply(add(one, actual_a), add(one, actual_b)), evar)
        e_den = multiply(add(multiply(actual_a, actual_b), scale(one, -1)), add(one, evar))
        f_num = multiply(multiply(add(one, actual_a), pair_numerator), fvar)
        f_den = multiply(add(multiply(actual_a, c_num), scale(c_den, -1)), add(one, fvar))
        d_num = multiply(multiply(add(one, actual_b), pair_numerator), dvar)
        d_den = multiply(add(multiply(actual_b, c_num), scale(c_den, -1)), add(one, dvar))
        return ((0, actual_a, one), (1, actual_b, one), (2, c_num, c_den),
                (4, e_num, e_den), (5, f_num, f_den), (3, d_num, d_den))

    actual_a = add(one, avar)
    b_num = add(one, multiply(multiply(actual_a, actual_a), bvar))
    b_den = multiply(actual_a, add(one, bvar))
    e_num = multiply(multiply(add(one, actual_a), add(one, multiply(actual_a, bvar))), evar)
    e_den = multiply(multiply(actual_a, monomials("abcdef", "ab")), add(one, evar))
    if exceeded == 1:
        c_num = cvar
        c_den = multiply(actual_a, add(one, cvar))
        return ((0, actual_a, one), (1, b_num, b_den), (2, c_num, c_den), (4, e_num, e_den))

    scaled_c = multiply(actual_a, cvar)
    c_num = add(b_num, multiply(scaled_c, b_den))
    c_den = multiply(multiply(actual_a, b_num), add(one, cvar))
    inside = add(b_num, multiply(scaled_c, add(one, multiply(actual_a, bvar))))
    f_num = multiply(multiply(add(one, actual_a), inside), fvar)
    f_den = multiply(multiply(actual_a, monomials("abcdef", "ac")), add(one, fvar))
    return ((0, actual_a, one), (1, b_num, b_den), (2, c_num, c_den), (4, e_num, e_den), (5, f_num, f_den))


def verify_capped_regions(q):
    # Keep the degree along the crossing ray as an extra exponent while
    # computing all five lower coefficients with the same denominator.
    radial = {index+(sum(index[3:]),): value for index, value in q.items() if sum(index[3:]) < 5}
    for exceeded in (1, 2, 3):
        substitutions = [(axis, {p+(0,): v for p, v in numerator.items()},
                          {p+(0,): v for p, v in denominator.items()})
                         for axis, numerator, denominator in product_substitutions(exceeded)]
        projected, degrees = project_polynomial(radial, substitutions)
        pieces = [{p[:-1]: v for p, v in projected.items() if p[-1] == degree} for degree in range(5)]
        if exceeded == 1:
            boundary = {1: degrees[1]+degrees[3], 2: degrees[2]}
        elif exceeded == 2:
            boundary = {2: degrees[2]+degrees[4]}
        else:
            boundary = {0: 0, 2: degrees[2]+degrees[4]+degrees[5]}
        for order in range(1, 6):
            polynomial = add(*(scale(piece, comb(5, order)-comb(j, order))
                               for j, piece in enumerate(pieces)))
            require(positive_coefficients(polynomial) and
                    any(all(index[axis] == degree for axis, degree in boundary.items())
                        for index in polynomial),
                    f"Incorrect radial extrapolation coefficient {order} with {exceeded} CCF caps")


def verify():
    require(tuple(CONTACTS[i] for i in AXES) == ("1423", "3241", "4132", "2413", "4312", "2341"),
            "Incorrect singleton and crossed contact labels")
    indices, vectors, pencils, shift, actions = certificate_data()
    mirror = transpose_action(indices, vectors, pencils, shift)
    actions = actions + [tuple(mirror[i] for i in action) for action in actions]
    slice_actions = [action for action in actions if tuple(sorted(action[i] for i in AXES)) == AXES]
    require({tuple(action[i] for i in (3, 4, 5)) for action in slice_actions} ==
            set(permutations((3, 4, 5))), "Expected all permutations of the three singleton axes")
    partner = {3: 8, 4: 11, 5: 9}
    require(all(action[pair] == partner[action[singleton]] for action in slice_actions
                for singleton, pair in partner.items()), "Expected the opposite crossed pairs to move accordingly")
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
    verify_capped_regions(q)
    require(evaluate(q, endpoint) < 0 and evaluate(triangle, endpoint) < 0,
            "The endpoint must be beyond the unique positive root")
    require(negative_index(height_pencil(local_pencils, shift, k, p, origin)) == 7 and
            negative_index(height_pencil(local_pencils, shift, k, p, endpoint)) == 5,
            "Incorrect reference indices for the two ends of a crossing ray")
    print("Verified all singleton product regions, the radial extrapolation, and exact endpoint indices.")
    return AXES


if __name__ == "__main__":
    verify()
