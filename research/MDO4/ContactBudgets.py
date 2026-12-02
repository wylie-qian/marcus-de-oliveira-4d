"""Verify and enumerate the five- and six-axis support tests."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import json
from math import gcd
from pathlib import Path
import sys

from HoldenFourAxes import principal_certificate
from HoldenSubface import verify_subface_candidates
from HoldenTriples import transpose_action
from IsoclinicGlobal import CONTACTS, require
from IsoclinicGlobalClassical import DEGREE, certificate_data, interpolate_monomials
from SevenContactPolynomial import verify_monomials


def coefficient_sections(coefficients):
    by_support = defaultdict(list)
    for powers, value in coefficients.items():
        support = frozenset(i for i, power in enumerate(powers) if power)
        if value and len(support) <= 6:
            # The interpolation table uses half the ordinary block coefficient.
            by_support[support].append((powers, value * 2**(DEGREE - sum(powers))))

    @lru_cache(maxsize=None)
    def section(axes):
        selected = frozenset(axes)
        result = {tuple(powers[i] for i in axes): value
                  for support, terms in by_support.items() if support <= selected
                  for powers, value in terms}
        divisor = gcd(*result.values())
        return {p: v//divisor for p, v in result.items()}

    return section


def divide_factor(polynomial, factor):
    """Exact multivariate long division using lexicographic monomial order."""
    head = max(factor)
    leading = factor[head]
    residual = polynomial.copy()
    quotient = {}
    while residual:
        term = max(residual)
        powers = tuple(i-j for i, j in zip(term, head))
        require(min(powers) >= 0 and residual[term] % leading == 0,
                "The proposed factor does not divide the interpolation polynomial")
        value = residual[term] // leading
        quotient[powers] = value
        for p, v in factor.items():
            index = tuple(i+j for i, j in zip(powers, p))
            residual[index] = residual.get(index, 0) - value*v
            if not residual[index]:
                del residual[index]
    return quotient


def parse_factor(text, dimension):
    terms = {}
    for word in text.split():
        letters = word.lstrip("-")
        require(letters == "1" or all("a" <= c < chr(97+dimension) for c in letters),
                "Invalid variable in the factor data")
        powers = tuple(letters.count(chr(97+i)) for i in range(dimension))
        require(powers not in terms, "Duplicate monomial")
        terms[powers] = -1 if word.startswith("-") else 1
    require(terms.get((0,)*dimension) == 1, "The factor must be oriented at the origin")
    return terms


def dominates_section(factor, axis):
    """Look for r_j >= 0 with [x^j]F >= r_j F|_{x=0} coefficientwise."""
    slices = defaultdict(dict)
    for p, v in factor.items():
        slices[p[axis]][p[:axis] + p[axis+1:]] = v
    base = slices.pop(0)
    for row in slices.values():
        lower, upper = Fraction(0), None
        for p in base.keys() | row.keys():
            constant, value = base.get(p, 0), row.get(p, 0)
            if constant < 0:
                lower = max(lower, Fraction(value, constant))
            elif constant > 0:
                bound = Fraction(value, constant)
                upper = bound if upper is None else min(upper, bound)
            elif value < 0:
                return False
        if upper is not None and lower > upper:
            return False
    return True


def factor_certificate(polynomial, encoded, known_sections):
    factors = []
    residual = polynomial
    dimension = len(next(iter(polynomial)))
    for text in encoded:
        factor = parse_factor(text, dimension)
        residual = divide_factor(residual, factor)
        factors.append(factor)
    factors.append(residual)
    return all(factor.get((0,)*dimension, 0) > 0 and
               (min(factor.values()) >= 0 or
                any(dominates_section(factor, i) for i in known_sections))
               for factor in factors)


def verify():
    indices, directions, pencils, shift, even_actions = certificate_data()
    mirror = transpose_action(indices, directions, pencils, shift)
    actions = even_actions + [tuple(mirror[i] for i in g) for g in even_actions]
    require(len(set(actions)) == 24, "Incorrect stabilizer of the reference gap")
    normalized = interpolate_monomials(directions, pencils, shift, even_actions)
    sections = coefficient_sections(verify_monomials(normalized))
    del normalized

    @lru_cache(maxsize=None)
    def canonical(axes):
        return min(tuple(sorted(g[i] for i in axes)) for g in actions)

    def representatives(size):
        return sorted({canonical(I) for I in combinations(range(13), size)})

    data = json.loads(Path(__file__).with_name("contact-factors.json").read_text())
    factors = {tuple(map(int, key.split(","))): value for key, value in data.items()}
    known = {I for k in range(5) for I in representatives(k)}
    statuses = {}
    for size in (5, 6):
        for axes in representatives(size):
            polynomial = sections(axes)
            principal = tuple(i for i, axis in enumerate(axes) if axis < 3)
            lower = [i for i in range(size) if canonical(axes[:i]+axes[i+1:]) in known]
            if min(polynomial.values()) >= 0:
                method = "coefficients"
            elif len(principal) >= 2 and any(
                principal_certificate(polynomial, i, tuple(j for j in principal if i != j))
                for i in principal
            ):
                method = "principal"
            elif axes in factors and factor_certificate(polynomial, factors[axes], lower):
                method = "factors"
            elif any(dominates_section(polynomial, i) for i in lower):
                method = "deletion"
            else:
                method = "remaining"
            statuses[axes] = method
            if method != "remaining":
                known.add(axes)
        counts = Counter(statuses[I] for I in representatives(size))
        expected = ({"coefficients":25, "principal":10, "deletion":5, "factors":11, "remaining":30}
                    if size == 5 else
                    {"coefficients":12, "principal":6, "factors":12, "remaining":76})
        require(counts == expected, f"Unexpected classification at size {size}: {counts}")
    require(set(factors) == {I for I, stage in statuses.items() if stage == "factors"},
            "Unused or missing factor certificates")
    print("Five active axes: 51 of 81 classes pass. Six active axes: 30 of 106 pass.")
    extra = verify_subface_candidates(sections, known, canonical)
    require(extra.isdisjoint(known), "The extra certificates overlap the previous counts")
    known.update(extra)
    remaining = sorted((I for I in statuses if I not in known), key=lambda I: (len(I), I))
    require(Counter(map(len, remaining)) == {5:16, 6:67}, "Incorrect residual support counts")
    print("Remaining strict support tests: 16 eight-contact and 67 seven-contact classes.")
    if sys.argv[1:] == ["--remaining"]:
        for I in remaining:
            print(13-len(I), " ".join(CONTACTS[i] for i in I))
    return sections, known, remaining


if __name__ == "__main__":
    verify()
