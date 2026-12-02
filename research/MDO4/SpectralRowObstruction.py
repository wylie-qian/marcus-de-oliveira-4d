"""Check where the gap Hessian has no kernel at an algebraic matching root."""

from fractions import Fraction
from math import factorial, lcm

from HoldenFiveCycles import combine, combined_pencil
from HoldenThreeSingletonCycles import AXES as THREE_SINGLETONS
from HoldenTriples import block_directions
from IsoclinicGlobal import require
from IsoclinicGlobalClassical import SCALE, certificate_data, determinant, quadratic
from SpectralInertia import CROSSED_TRIANGLE, MIXED, PRINCIPAL_TRIANGLE, SINGLETON_TRIANGLE
from SpectralInertia import TWO_PRINCIPALS, references


RAYS = (
    (MIXED[0], (0, 2, 2, 2, 2, 2), (1, 0, 0, 0, 0, 0),
     (-23, 702, 117), (65, 9), (0, 1)),
    (MIXED[3], (0, 2, 2, 2, 2, 2), (1, 0, 0, 0, 0, 0),
     (-5, 188), (299, 31), (0, 1)),
    (MIXED[3], (0, 1, 1, 3, 4, 1), (1, 0, 0, 0, 0, 0),
     (-1225, -9013, 566), (1,), (1, 20)),
    (TWO_PRINCIPALS, (4, Fraction(1, 8), 0, 0, 1, 1), (0, 0, 2, 1, 0, 0),
     (-100, -1995, 268), (32, 99, 50), (0, 10)),
    (THREE_SINGLETONS, (Fraction(1, 2),) * 3 + (0, 0, 0), (0, 0, 0, 1, 2, 3),
     (-19683, -96228, -239004, -289104, -167840, 25344), (1,), (0, 20)),
)


def value(coefficients, t):
    result = 0
    for coefficient in reversed(coefficients):
        result = coefficient + t * result
    return result


def trim(coefficients):
    while coefficients and coefficients[-1] == 0:
        coefficients.pop()
    return coefficients


def interpolate(samples):
    """Convert exact forward differences into ordinary coefficients."""
    coefficients = [Fraction(0)] * len(samples)
    falling = [1]
    for degree in range(len(samples)):
        leading = Fraction(samples[0], factorial(degree))
        for i, coefficient in enumerate(falling):
            coefficients[i] += leading * coefficient
        samples = [right - left for left, right in zip(samples, samples[1:])]
        falling = [right - degree * left for right, left in zip([0] + falling, falling + [0])]
    return trim(coefficients)


def polynomial_gcd(left, right):
    left, right = [Fraction(x) for x in left], [Fraction(x) for x in right]
    while right:
        while len(left) >= len(right):
            degree = len(left) - len(right)
            factor = left[-1] / right[-1]
            for i, coefficient in enumerate(right):
                left[i + degree] -= factor * coefficient
            trim(left)
        left, right = right, left
    return [coefficient / left[-1] for coefficient in left]


def verify_row_obstructions():
    indices, vectors, pencils, shift, _ = certificate_data()
    vectors, pencils = block_directions(indices, vectors, pencils)
    scales = (SCALE,) + (2,) * 13
    require(all(x % s == 0 for g, s in zip(vectors, scales) for x in g) and
            all(x % s == 0 for h, s in zip(pencils, scales) for row in h for x in row),
            "Expected integral ordinary-coordinate data")
    vectors = [[x // s for x in g] for g, s in zip(vectors, scales)]
    pencils = [[[x // s for x in row] for row in h] for h, s in zip(pencils, scales)]

    def evaluate(axes, point, scale):
        local = (0, *(i + 1 for i in axes))
        g = combine([vectors[i] for i in local], point)
        hessian = combined_pencil([pencils[i] for i in local], point)
        g = [int(scale * x) for x in g]
        hessian = [[int(scale * x) for x in row] for row in hessian]
        k, c = quadratic(shift, g), quadratic(hessian, g)
        cleared = [[c * j - 3 * k * a for j, a in zip(row, other)]
                   for row, other in zip(shift, hessian)]
        return k, determinant(hessian), determinant(cleared)

    fixed = {tuple(range(7, 13)), SINGLETON_TRIANGLE, PRINCIPAL_TRIANGLE, CROSSED_TRIANGLE}
    checked = set()
    for axes, point, _ in references():
        if axes in fixed:
            k, gap, cleared = evaluate(axes, point, lcm(*(x.denominator for x in point)))
            require(k != 0 and gap != 0 and cleared == 0, f"Incorrect regular gap Hessian at {axes}")
            checked.add(axes)
    require(checked == fixed, "A fixed reference is missing")

    for axes, intercept, slope, root_factor, other_factor, (lo, hi) in RAYS:
        scale = lcm(*(x.denominator for x in intercept + slope))
        samples = [evaluate(axes, tuple(x + t * y for x, y in zip(intercept, slope)), scale)
                   for t in range(43)]
        k, gap, cleared = zip(*samples)
        square = [(value(root_factor, t) * value(other_factor, t)) ** 2 for t in range(43)]
        multiplier = Fraction(cleared[0], k[0] ** 12 * square[0])
        require(multiplier < 0 and all(a == multiplier * b ** 12 * q
                                      for a, b, q in zip(cleared, k, square)),
                f"Incorrect exact determinant identity at {axes}")
        require(value(root_factor, lo) * value(root_factor, hi) < 0,
                f"Expected a positive matching root at {axes}")
        for polynomial in (interpolate(list(k[:3])), interpolate(list(gap[:15]))):
            common = polynomial_gcd(polynomial, root_factor)
            require(common[0] > 0 and all(x >= 0 for x in common),
                    f"A positive matching root meets a gap Hessian or quadratic zero at {axes}")
    print("Verified invertible gap Hessians at algebraic matching roots in eight classes.")


if __name__ == "__main__":
    verify_row_obstructions()
