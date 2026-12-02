"""Check exact rank, inertia, and transverse derivatives at the spectral references."""

from fractions import Fraction
from math import lcm, prod

from BlockCone import row_reduce
from HoldenChambersTriangle import AXES as CROSSED_TRIANGLE
from HoldenFiveCycles import combine, combined_pencil, evaluate, multiply, section_polynomials
from HoldenPrincipalTriangle import AXES as PRINCIPAL_TRIANGLE
from HoldenTangent import AXES as MIXED, section
from HoldenTriples import block_directions
from HoldenTwoPrincipalCycles import AXES as TWO_PRINCIPALS
from HoldenTwoPrincipalTriangle import AXES as SINGLETON_TRIANGLE
from IsoclinicGlobal import require
from IsoclinicGlobalClassical import SCALE, certificate_data, determinant, quadratic


HEIGHT_ONLY_REFERENCES = {
    (MIXED[-1], (Fraction(176, 7), 1, 1, 3, 3, 1)):
        ((11, 13), Fraction(-1692, 7), Fraction(-1639758140055, 214939795456)),
    (TWO_PRINCIPALS, (4, Fraction(1, 8), 10, 10, 1, 1)):
        ((10, 13), Fraction(-67, 2), Fraction(-180758563, 17740888)),
}


def references():
    yield tuple(range(7, 12)), (2, 2, 2, 2, Fraction(5, 3)), tuple(range(5))
    yield tuple(range(7, 13)), (1,) * 6, tuple(range(6))
    for index, axes in enumerate(MIXED):
        point = [0, 2, 2, 2, 2, 2]
        point[3 if index == 2 else 5] = Fraction(5, 3)
        # The a-derivative can vanish at this limit. Transversality in the
        # common crossed scale suffices to label the two sides by sign of Q.
        yield axes, tuple(point), (1, 2, 3, 4, 5)
    yield MIXED[-1], (Fraction(176, 7), 1, 1, 3, 3, 1), (0,)
    yield TWO_PRINCIPALS, (4, Fraction(1, 8), 10, 10, 1, 1), (2, 3)
    halves = (Fraction(1, 2),) * 3
    yield SINGLETON_TRIANGLE, halves + (Fraction(777, 55), 12, 12), (3, 4, 5)
    yield PRINCIPAL_TRIANGLE, halves + (12, 12, 12), (3, 4, 5)
    yield CROSSED_TRIANGLE, halves + (8, 361, 8), (3, 5)


def directional_derivative(polynomial, point, direction):
    derivative = 0
    for powers, coefficient in polynomial.items():
        for i, power in enumerate(powers):
            if power and direction[i]:
                value = prod(x ** (k - int(i == j)) for j, (x, k) in enumerate(zip(point, powers)))
                derivative += coefficient * power * direction[i] * value
    return derivative


def verify_height_only_reference(shift, reduced, pivots, k, expected):
    free = tuple(i for i in range(14) if i not in pivots)
    free_expected, k_expected, second_expected = expected
    require(free == free_expected and k == k_expected < 0, "Incorrect height-only reference")
    basis = []
    for col in free:
        vector = [Fraction(i == col) for i in range(14)]
        for i, pivot in enumerate(pivots):
            vector[pivot] = -reduced[i][col]
        basis.append(vector)
    first, second = basis
    total = [x + y for x, y in zip(first, second)]
    require(quadratic(shift, first) == 0 and
            quadratic(shift, second) == quadratic(shift, total) == second_expected < 0,
            "Expected the diagonal height form with one negative coefficient")


def verify_inertia_references(sections=None):
    indices, vectors, pencils, shift, _ = certificate_data()
    vectors, pencils = block_directions(indices, vectors, pencils)
    for axes, point, moving in references():
        local = (0, *(i + 1 for i in axes))
        sampled_vectors = [vectors[i] for i in local]
        sampled_pencils = [pencils[i] for i in local]
        if sections is not None:
            q = sections(axes)
        elif len(axes) == 5:
            _, _, positive, other, _ = section_polynomials()
            q = multiply(positive, other)
        else:
            _, _, q = section(sampled_vectors, sampled_pencils, shift)
        if moving == (0,):
            direction = (1,) + (0,) * (len(axes) - 1)
        else:
            direction = tuple(x if i in moving else 0 for i, x in enumerate(point))
        require(evaluate(q, point) == 0 and directional_derivative(q, point, direction) != 0,
                f"A transverse direction at {axes} needs a simple matching root")
        scales = (SCALE,) + (2,) * len(axes)
        require(all(x % scale == 0 for v, scale in zip(sampled_vectors, scales) for x in v) and
                all(x % scale == 0 for m, scale in zip(sampled_pencils, scales) for v in m for x in v),
                "The ordinary-coordinate pencils must be integral")
        vector_parts = [[v // scale for v in row] for row, scale in zip(sampled_vectors, scales)]
        pencil_parts = [[[v // scale for v in row] for row in matrix]
                        for matrix, scale in zip(sampled_pencils, scales)]
        gap = combine(vector_parts, point)
        hessian = combined_pencil(pencil_parts, point)
        k = quadratic(shift, gap)
        require(k != 0, f"The height at {axes} needs nonzero K")
        cubic = quadratic(hessian, gap)
        height = Fraction(cubic, 3 * k)
        real_hessian = [[height * s - v for s, v in zip(a, b)] for a, b in zip(shift, hessian)]
        reduced, keep = row_reduce(real_hessian)
        require(len(keep) == 12, f"Expected rank twelve at {axes}")
        minor = [[real_hessian[i][j] for j in keep] for i in keep]
        denominator = lcm(*(v.denominator for row in minor for v in row))
        require(determinant([[int(v * denominator) for v in row] for row in minor]) < 0,
                f"Expected a negative nonsingular principal minor at {axes}")
        witness = HEIGHT_ONLY_REFERENCES.get((axes, point))
        if witness is not None:
            verify_height_only_reference(shift, reduced, keep, k, witness)
    print("Verified exact rank, minor sign, and transverse simplicity at eleven spectral references.")


if __name__ == "__main__":
    verify_inertia_references()
