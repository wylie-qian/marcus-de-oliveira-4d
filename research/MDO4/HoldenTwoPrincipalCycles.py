"""Exact cubic-tangent test for two principal and four four-cycle axes."""

from fractions import Fraction

from HoldenFiveCycles import add, monomials, multiply, scale
from HoldenTangent import positive_coefficients, section, split, verify_reference
from HoldenTriples import block_directions, transpose_action
from IsoclinicGlobal import CONTACTS, require
from IsoclinicGlobalClassical import SCALE, certificate_data


AXES = (0, 1, 9, 10, 11, 12)


def powers(polynomial, degree):
    result = [{(0,) * len(next(iter(polynomial))): 1}]
    for _ in range(degree):
        result.append(multiply(result[-1], polynomial))
    return result


def substitute(polynomial, axis, numerator, denominator):
    """Substitute a polynomial quotient and clear the denominator."""
    degree = max(index[axis] for index in polynomial)
    pieces = [{} for _ in range(degree+1)]
    for index, value in polynomial.items():
        pieces[index[axis]][index[:axis] + (0,) + index[axis+1:]] = value
    top, bottom = powers(numerator, degree), powers(denominator, degree)
    return add(*(multiply(multiply(piece, top[i]), bottom[degree-i])
                 for i, piece in enumerate(pieces)))


def verify_zero_height(scaled_section):
    # Here a denotes the excess over 1+e+f and b parametrizes the principal
    # product as b/(1+b). Use c for the ratio of the two crossing coefficients.
    fixed = monomials("abcef", "1 e f")
    principal = add(fixed, monomials("abcef", "a"))
    product_denominator = monomials("abcef", "1 b")
    numerator = add(multiply(multiply(principal, product_denominator), fixed),
                    monomials("abcef", "b ab"))
    denominator = multiply(multiply(principal, product_denominator),
                           monomials("abcef", "a ac"))

    pieces = [{} for _ in range(5)]
    for index, value in scaled_section.items():
        piece = pieces[index[2]+index[3]]
        reduced = index[:3] + index[4:]
        piece[reduced] = piece.get(reduced, 0) + value
    top, bottom = powers(numerator, 4), powers(denominator, 4)
    cleared = add(*(multiply(multiply(piece, top[i]), bottom[4-i])
                    for i, piece in enumerate(pieces)))
    require(positive_coefficients(cleared), "A matching root must occur past the zero height threshold")


def verify():
    indices, vectors, pencils, shift, actions = certificate_data()
    mirror = transpose_action(indices, vectors, pencils, shift)
    actions = actions + [tuple(mirror[i] for i in action) for action in actions]
    require(any(tuple(action[i] for i in AXES) == (1, 0, 11, 12, 9, 10) for action in actions),
            "Expected the symmetry exchanging the two principal coefficients")
    require(tuple(CONTACTS[i] for i in AXES) == ("2143", "3412", "4312", "3421", "2341", "4123"),
            "Incorrect principal and crossed contact labels")
    vectors, pencils = block_directions(indices, vectors, pencils)
    local_vectors = [vectors[0]] + [vectors[i+1] for i in AXES]
    local_pencils = [pencils[0]] + [pencils[i+1] for i in AXES]
    k, p, q = section(local_vectors, local_pencils, shift)
    require(k == add(monomials("abcdef", "1 c d e f ab ce cf de df"),
                     scale(monomials("abcdef", "ac ad be bf"), -1)),
            "Incorrect quadratic-height threshold")

    one = monomials("abcdef", "1")
    a, b = monomials("abcdef", "a"), monomials("abcdef", "b")
    unit_a, unit_b = add(one, a), add(one, b)
    small = substitute(substitute(q, 0, a, unit_a), 1, b, unit_b)
    require(positive_coefficients(small), "Expected positivity for two principal coefficients below one")

    principal_band = substitute(substitute(q, 1, b, a), 1, b, unit_b)
    part = substitute(principal_band, 0, unit_a, one)
    part = substitute(part, 0, monomials("abcdef", "ae af"), unit_a)
    require(positive_coefficients(part) and positive_coefficients(split(part)[0]),
            "Expected positivity on the bounded principal band")

    shifted = substitute(principal_band, 0, monomials("abcdef", "1 a e f"), one)
    require(positive_coefficients(split(shifted)[0]), "Expected positivity on the upper band boundary")
    crossing_degrees = [{index: value for index, value in shifted.items() if index[2]+index[3] == i}
                        for i in range(5)]
    require(max(index[2]+index[3] for index in shifted) == 4 and
            all(positive_coefficients(piece) for piece in crossing_degrees[:3]) and
            positive_coefficients(scale(crossing_degrees[4], -1)),
            "Expected a unique simple root in the common crossing scale")
    verify_zero_height(shifted)

    scales = [SCALE] + [2] * 6
    require(all(value % divisor == 0 for divisor, pencil in zip(scales, local_pencils)
                for row in pencil for value in row), "Expected integral undoubled pencils")
    local_pencils = [[[value//divisor for value in row] for row in pencil]
                     for divisor, pencil in zip(scales, local_pencils)]
    verify_reference(local_pencils, shift, k, p, q, (4, Fraction(1, 8), 10, 10, 1, 1),
                     omitted=(0, 1))
    print("Verified the principal bands, connected crossing-scale root, and reference Hessian.")
    return AXES


if __name__ == "__main__":
    verify()
