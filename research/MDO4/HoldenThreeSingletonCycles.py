"""Check the singleton product region and the radial inertia reference points."""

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
    """Parametrize one or two exceeded singleton products and their CCF caps."""
    one = monomials("abcdef", "1")
    avar, bvar, cvar, evar, fvar = [monomials("abcdef", x) for x in "abcef"]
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


def verify_one_large_product(q, triangle, endpoint):
    substitutions = product_substitutions(1)
    radial = [{index: value for index, value in q.items() if index[3]+index[5] == degree}
              for degree in range(5)]
    require(max(index[3]+index[5] for index in q) == 4, "Incorrect two-crossing radial degree")
    projected, degrees = project_polynomial(q, substitutions)
    boundary_degrees = (degrees[1]+degrees[3], degrees[2])
    for degree in range(3):
        piece = {index: value for index, value in projected.items() if index[3]+index[5] == degree}
        require(positive_coefficients(piece) and
                any(index[1:3] == boundary_degrees and (degree or index[4] == 0) for index in piece),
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
        projected, degrees = project_polynomial(difference, substitutions)
        require(positive_coefficients(projected) and
                any(index[1:3] == (degrees[1]+degrees[3], degrees[2]) for index in projected),
                "Expected the cubic radial coefficients to dominate the leading coefficient")

    direction = endpoint[:3] + (1, endpoint[4], 1)
    require(all(evaluate(row, direction) > 0 for row in radial[:3]) and
            evaluate(radial[4], direction) < 0, "Expected a unique positive root at the second reference")


def verify_two_large_products(q, triangle, endpoint):
    require(max(index[3] for index in q) == 2, "Incorrect single-crossing degree")
    constant, linear, leading = [
        {index[:3]+(0,)+index[4:]: value for index, value in q.items() if index[3] == degree}
        for degree in range(3)]
    substitutions = product_substitutions(2)
    projected, degrees = project_polynomial(constant, substitutions)
    require(positive_coefficients(projected) and
            any(index[2] == degrees[2]+degrees[4] and index[4:] == (0, 0) for index in projected),
            "Expected positive constant even at bc = 1 and e = f = 0")

    cubic = multiply(triangle, monomials("abcdef", "eef eff"))
    quartic = multiply(triangle, monomials("abcdef", "eeff"))
    for polynomial, top in ((leading, cubic), (linear, quartic)):
        residual, _ = project_polynomial(add(polynomial, scale(top, -1)), substitutions)
        require(positive_coefficients(residual), "Incorrect positive remainder below the triangle term")

    # This relation suffices when the triangle term is negative and the leading
    # coefficient of the single-crossing quadratic is nonnegative.
    relation = add(multiply(monomials("abcdef", "e f"), linear),
                   scale(multiply(monomials("abcdef", "ef"), leading), -1))
    projected, _ = project_polynomial(relation, substitutions)
    chi, _ = project_polynomial(triangle, substitutions)
    multiplier = {
        (10,1,1,0,2,2):11909, (10,1,1,0,2,3):18766, (10,1,1,0,3,2):16174,
        (10,1,1,0,3,3):17319, (11,1,1,0,2,2):29811, (11,1,1,0,2,3):10955,
        (11,1,1,0,3,2):18082, (11,1,1,0,3,3):14934, (12,2,2,0,1,1):35427,
        (13,2,0,0,3,3):1257, (13,2,1,0,2,2):5646, (13,2,1,0,3,2):58886,
        (13,2,1,0,3,3):50707, (13,2,2,0,1,1):10863, (14,2,1,0,2,2):9531,
        (14,2,1,0,2,3):11725, (15,3,1,0,3,2):44195, (15,3,1,0,3,3):23035,
        (16,3,1,0,2,2):6309, (16,3,1,0,2,3):4710, (16,3,2,0,1,1):6349,
        (18,4,1,0,3,2):2524, (18,4,1,0,3,3):2124, (18,4,2,0,1,1):441,
        (19,4,1,0,2,2):183, (19,4,1,0,2,3):183,
    }
    require(positive_coefficients(multiplier) and
            positive_coefficients(add(scale(projected, 1000), multiply(chi, multiplier))),
            "Incorrect positive combination under the triangle condition")

    def extra_crossings(e_degree, f_degree):
        return {index[:4]+(0,0): value for index, value in leading.items()
                if index[4:] == (e_degree, f_degree)}

    unit = monomials("abcdef", "1 a")
    first = multiply(multiply(monomials("abcdef", "1 a b c ab ac bc abc"), unit),
                     add(unit, scale(monomials("abcdef", "bc"), -1)))
    linear_factor = add(multiply(monomials("abcdef", "ab"),
                                 add(monomials("abcdef", "1 b c bc"), scale(monomials("abcdef", "a"), -1))),
                        scale(monomials("abcdef", "1 a b c ac"), 2), monomials("abcdef", "bb"),
                        scale(monomials("abcdef", "bbcc"), -1), scale(monomials("abcdef", "bcc"), -2))
    expected_e = multiply(unit, linear_factor)
    expected_f = {(i,k,j,l,m,n): value for (i,j,k,l,m,n), value in expected_e.items()}
    require(extra_crossings(0,0) == first and extra_crossings(1,0) == expected_e and
            extra_crossings(0,1) == expected_f and
            {index: value for index, value in leading.items() if sum(index[4:]) >= 3} == cubic,
            "Incorrect coefficients giving the connected large-root region")
    require(evaluate(constant, endpoint) > 0 and evaluate(leading, endpoint) < 0,
            "Expected a unique positive root at the single-crossing reference")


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
    verify_one_large_product(q, triangle, endpoint)
    verify_two_large_products(q, triangle, endpoint)
    require(evaluate(q, endpoint) < 0 and evaluate(triangle, endpoint) < 0,
            "The endpoint must be beyond the unique positive root")
    require(negative_index(height_pencil(local_pencils, shift, k, p, origin)) == 7 and
            negative_index(height_pencil(local_pencils, shift, k, p, endpoint)) == 5,
            "Incorrect reference indices for the two ends of a crossing ray")
    print("Verified three radial exclusions, the singleton product regions, and exact endpoint indices.")


if __name__ == "__main__":
    verify()
