"""Verify positive combinations of matching-polynomial factors on proper slices."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
import json
from math import gcd
from pathlib import Path

from HoldenTriples import transpose_action
from IsoclinicGlobal import require
from IsoclinicGlobalClassical import DEGREE, certificate_data


def exponents(code, dimension):
    require(type(code) is int and 0 <= code < 10**dimension, "Invalid monomial code")
    powers = tuple(map(int, str(code).zfill(dimension)))
    require(sum(powers) <= DEGREE, "Unexpected polynomial degree")
    return powers


def polynomial(entries, dimension):
    result = {}
    for code, value in entries:
        powers = exponents(code, dimension)
        require(powers not in result and type(value) is int and value != 0,
                "Invalid polynomial coefficient")
        result[powers] = value
    require(result.get((0,)*dimension, 0) > 0, "The polynomial requires a positive constant")
    return result


def multiply(left, right):
    result = Counter()
    for a, x in left.items():
        for b, y in right.items():
            result[tuple(i+j for i,j in zip(a,b))] += x*y
    return {powers: value for powers,value in result.items() if value}


def embed(poly, previous, axes):
    return {tuple(dict(zip(previous,powers)).get(i,0) for i in axes): value
            for powers,value in poly.items()}


def primitive(poly):
    divisor = gcd(*poly.values())
    return {powers: value//divisor for powers,value in poly.items() if value}


def divides(dividend, divisor):
    remainder = {powers: value for powers,value in dividend.items() if value}
    order = lambda powers: (sum(powers), powers)
    top = max(divisor, key=order)
    while remainder:
        lead = max(remainder, key=order)
        shift = tuple(i-j for i,j in zip(lead,top))
        if min(shift) < 0:
            return False
        quotient = Fraction(remainder[lead], divisor[top])
        for powers, value in divisor.items():
            monomial = tuple(i+j for i,j in zip(powers,shift))
            coefficient = remainder.get(monomial,0)-quotient*value
            if coefficient:
                remainder[monomial] = coefficient
            else:
                remainder.pop(monomial, None)
    return True


def representatives():
    indices, directions, pencils, shift, actions = certificate_data()
    mirror = transpose_action(indices, directions, pencils, shift)
    actions = actions + [tuple(mirror[i] for i in action) for action in actions]
    require(len(set(actions)) == 24, "Expected the full stabilizer of the reference")

    @lru_cache(maxsize=None)
    def representative(axes):
        return min(tuple(sorted(action[i] for i in axes)) for action in actions)

    return representative


def verified_generators(records, sections):
    generators = []
    for kind, a, b in records:
        match kind:
            case "star":
                require(a in range(3) and b and b == sorted(set(b)) and
                        all(i in range(3) and i != a for i in b), "Invalid principal axes")
                axes = tuple(sorted([a]+b))
                poly = {tuple(int(i in (a,j)) for i in axes): -1 for j in b}
                poly[(0,)*len(axes)] = 1
                generators.append((axes, poly, frozenset()))
            case "factor":
                axes = tuple(a)
                require(0 < len(axes) <= 5 and tuple(sorted(set(axes))) == axes and
                        all(i in range(13) for i in axes), "Invalid proper slice")
                poly = polynomial(b, len(axes))
                require(divides(sections(axes), poly), "The strict generator must divide the slice")
                generators.append((axes, poly, frozenset((axes,))))
            case "product":
                require(0 <= a < len(generators) and 0 <= b < len(generators),
                        "A product must reference previously checked generators")
                left, p, lreq = generators[a]
                right, q, rreq = generators[b]
                axes = tuple(sorted(set(left)|set(right)))
                poly = multiply(embed(p,left,axes), embed(q,right,axes))
                generators.append((axes, poly, lreq|rreq))
            case _:
                raise ValueError("Unknown positive generator")
    return generators


def verify_subface_candidates(sections, known, representative=None):
    """Return the new strict-positive supports after exact polynomial checks."""
    if representative is None:
        representative = representatives()
    source = json.loads(Path(__file__).with_suffix(".json").read_text(encoding="utf8"))
    generators = verified_generators(source["generators"], sections)
    known = set(known)
    new = set()
    for raw_axes, factors in source["cases"]:
        axes = tuple(raw_axes)
        require(len(axes) in (5,6) and axes == tuple(sorted(set(axes))) and
                all(i in range(13) for i in axes) and representative(axes) == axes and
                axes not in known and axes not in new, "Expected a new canonical support")
        identity = {(0,)*len(axes): 1}
        total_degree = 0
        for data, multiplicity, terms in factors:
            factor = polynomial(data, len(axes))
            require(type(multiplicity) is int and multiplicity > 0, "Invalid multiplicity")
            total_degree += multiplicity*max(map(sum,factor))
            require(total_degree <= DEGREE, "Unexpected degree of the factorization")
            for _ in range(multiplicity):
                identity = multiply(identity, factor)
            remainder = Counter(factor)
            for reference, code, numerator, denominator in terms:
                require(0 <= reference < len(generators) and numerator > 0 and denominator > 0,
                        "Invalid multiplier")
                support, poly, prerequisites = generators[reference]
                require(set(support) <= set(axes) and
                        all(len(J) < len(axes) and representative(J) in known|new
                            for J in prerequisites), "A generator requires a proved proper slice")
                shift = exponents(code,len(axes))
                scale = Fraction(numerator,denominator)
                for powers,value in embed(poly,support,axes).items():
                    monomial = tuple(i+j for i,j in zip(powers,shift))
                    remainder[monomial] -= scale*value
            require(min(remainder.values()) >= 0, "Negative coefficient in the remainder")
        require(primitive(identity) == primitive(sections(axes)), "Incorrect slice factorization")
        new.add(axes)
    counts = Counter(map(len,new))
    require(counts == {5: 14, 6: 9}, "Incomplete subface certificates")
    print("Verified 14 five-axis and 9 six-axis supports by positive subface factors.")
    return new
