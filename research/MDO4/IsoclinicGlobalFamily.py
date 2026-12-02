"""Exact arbitrary-spectrum support for the equal-three quaternion family."""

from fractions import Fraction
from math import comb, factorial, prod

from BlockCone import PAIR_EVENTS, SINGLETONS, exceptional_rays, extreme_rays
from IsoclinicGlobal import LABELS, PERMS, dot, exceptional_value, parity, require
from IsoclinicGlobalClassical import (
    DEGREE, SCALE, certificate_data, interpolate_monomials, monomial_to_bernstein,
    simplex_bernstein_minimum, verify_classical_bernstein, verify_classical_weights,
)


def verify_exceptional_polynomials():
    rays = exceptional_rays()
    require(extreme_rays() == rays | SINGLETONS | PAIR_EVENTS,
            "The common-law test must include every extreme ray")
    signs = ((1, 1, 1, 1), (-1, 1, -1, 1), (-1, 1, 1, -1), (-1, -1, 1, 1))
    factor = [parity(p) * prod(signs[i][p[i]] for i in LABELS) for p in PERMS]
    degree = [sum(i == p[i] for i in LABELS) for p in PERMS]
    reference = tuple(exceptional_value(p, 1) for p in PERMS)
    require(reference in rays, "The exceptional reference must be an extreme ray")
    for ray in rays:
        poly = tuple(sum(ray[i] * factor[i] for i in range(24) if degree[i] == j)
                     for j in range(5))
        if ray == reference:
            require(poly == (0, -4, 6, 0, 2), "Incorrect exceptional reference polynomial")
        elif poly[1] < 0:
            a, b, c, d, e = poly
            require(c > 0 and 4*a*c > b*b and d >= 0 and e >= 0,
                    "An exceptional polynomial must be positive by completing the square")
        else:
            require(min(poly) >= 0, "An exceptional polynomial has a negative coefficient")


def verify_quadratic_cross_terms(shift, directions):
    # The lower bound for these cross terms is stronger than the classical bound.
    columns = [[Fraction(x, 2) for x in v] for v in directions[1:]]
    for three_cycle in columns[3:7]:
        for four_cycle in columns[7:]:
            require(sum(a * dot(row, four_cycle) for a, row in zip(three_cycle, shift)) >= Fraction(-1, 2),
                    "Incorrect cross term between the two cycle groups")


def verify_fixed_radii(monomials):
    for radii in ((Fraction(1, 2), Fraction(13, 8), Fraction(9, 8)),
                  (Fraction(1, 2), Fraction(79, 64), Fraction(2))):
        per_contact = (radii[0],) * 3 + (radii[1],) * 4 + (radii[2],) * 6
        minimum = simplex_bernstein_minimum(monomials, per_contact)
        require(minimum > 0, "Each fixed simplex must have positive coefficients")
        print(f"Verified {len(monomials):,} positive coefficients at radii {radii}.", flush=True)


def parameter_coefficient(index, doubles, triples, fours):
    """Scaled Bernstein coefficient of (8 t)^d (32 - 3 t)^p (9 t)^f."""
    return 8**doubles * 9**fours * sum(
        comb(triples, power) * 32**(triples-power) * (-3)**power *
        factorial(doubles+fours+power) * factorial(DEGREE-doubles-fours-power) *
        comb(index, doubles+fours+power)
        for power in range(triples+1)
    )


def verify_parametric_radii(monomials):
    # The three radii are (8 t, 32 - 3 t, 9 t)/16 for 0 <= t <= 1.
    groups = {p: (sum(p[:3]), sum(p[3:7]), sum(p[7:])) for p in monomials}
    base = {powers: value * (SCALE // 2)**sum(powers) * 16**(DEGREE-sum(powers)) *
            factorial(DEGREE-sum(powers)) * prod(factorial(p) for p in powers)
            for powers, value in monomials.items()}
    group_degrees = set(groups.values())
    denominator = SCALE**DEGREE * 16**DEGREE * factorial(DEGREE)**15
    for i in range(DEGREE + 1):
        weights = {key: parameter_coefficient(i, *key) for key in group_degrees}
        coefficients = monomial_to_bernstein({p: v * weights[groups[p]] for p, v in base.items()})
        minimum = min(coefficients.values())
        require(minimum >= 0 and (i != DEGREE or minimum > 0),
                "The tensor Bernstein coefficients must certify positivity for t > 0")
        require(coefficients[(0,) * 13] == 4 * denominator,
                "The barycentric reference coefficient must remain four")
    print(f"Verified {(DEGREE+1)*len(monomials):,} nonnegative tensor coefficients.", flush=True)


def verify():
    indices, directions, pencils, shift, actions = certificate_data()
    verify_exceptional_polynomials()
    verify_quadratic_cross_terms(shift, directions)
    verify_classical_weights(indices)
    monomials = interpolate_monomials(directions, pencils, shift, actions)
    verify_classical_bernstein(monomials)
    verify_fixed_radii(monomials)
    verify_parametric_radii(monomials)


if __name__ == "__main__":
    verify()
