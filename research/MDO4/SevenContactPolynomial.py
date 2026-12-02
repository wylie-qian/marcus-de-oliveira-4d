"""Verify the coefficient exclusion for seven-contact support tests."""
from itertools import combinations
from math import comb

from BlockCone import PERMS, check
from IsoclinicGlobal import CONTACTS
from IsoclinicGlobalClassical import DEGREE, SCALE, certificate_data, interpolate_monomials
from SevenContacts import patterns


def ordinary_block_coefficients(normalized):
    # With block coefficients 2*x_i, projective normalization divides them
    # by D = 1 + sum(x[:7]). Homogenize Q to degree nine and substitute D
    # for its leading variable, adding one x_i at a time.
    coeffs = {powers: value * SCALE**sum(powers) for powers, value in normalized.items()}
    for axis in range(7):
        result = {}
        for powers in coeffs:
            degree = powers[axis]
            slack = DEGREE - sum(powers)
            left, right = powers[:axis], powers[axis+1:]
            result[powers] = sum(
                comb(slack + degree - k, degree - k) * coeffs[left + (k,) + right]
                for k in range(degree + 1)
            )
        coeffs = result
    return coeffs


def verify_monomials(normalized):
    coeffs = ordinary_block_coefficients(normalized)
    check(coeffs[(0,) * 13] > 0, "The constant term must be positive")
    # At x=(1,...,1), the leading coordinate is eight. This also checks
    # the normalization and the conversion outside the interpolation grid.
    check(sum(coeffs.values()) == sum(
        value * SCALE**sum(powers) * 8**(DEGREE-sum(powers))
        for powers, value in normalized.items()
    ), "The ordinary block substitution changed the value of the polynomial")
    _, minimal = patterns()
    names = tuple("".join(str(j+1) for j in p) for p in PERMS)
    axes = tuple(names.index(label) for label in CONTACTS)
    negative = {
        frozenset(axes[i] for i, power in enumerate(powers) if power)
        for powers, value in coeffs.items() if value < 0
    }
    check(all(len(group) <= 6 for group in minimal),
          "Every certified minimal support must occur in the bounded enumeration")
    counts = []
    for size in range(1, 7):
        excluded = 0
        for active in combinations(axes, size):
            subset = frozenset(active)
            actual = any(group <= subset for group in negative)
            predicted = any(group <= subset for group in minimal)
            check(actual == predicted, "Incorrect classification of a restricted polynomial")
            excluded += int(not actual)
        counts.append(excluded)
    check(counts == [13, 75, 234, 414, 402, 178], "Incorrect positive orthant counts")
    print("The full degree-nine coefficient table excludes 178 of 1,716 labelled seven-contact cases.")
    return coeffs


if __name__ == "__main__":
    _, *data = certificate_data()
    verify_monomials(interpolate_monomials(*data))
