"""Check exact positivity certificates with coefficient order and budget constraints."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
import json
from math import comb
from pathlib import Path

from HoldenSubface import divides, embed, exponents, multiply, polynomial, primitive
from HoldenTriples import transpose_action
from IsoclinicGlobal import require
from IsoclinicGlobalClassical import certificate_data


def linear_combination(*terms):
    result = Counter()
    for multiplier, polynomial in terms:
        for powers, value in polynomial.items():
            result[powers] += multiplier*value
    return {powers: value for powers,value in result.items() if value}


def change_coordinates(poly, axes, operation):
    if operation is None:
        return poly
    kind, axis, parameter = operation
    i = axes.index(axis)
    bound = max(p[i] for p in poly) if kind == "upper" else None
    result = Counter()
    for powers,value in poly.items():
        exponent = powers[i]
        size = bound-exponent if kind == "upper" else exponent
        for k in range(size+1):
            q = list(powers)
            q[i] = exponent+k if kind == "upper" else k
            if kind == "order":
                q[axes.index(parameter)] += exponent-k
            result[tuple(q)] += value*comb(size,k)
    return {powers: value for powers,value in result.items() if value}


def check_chambers(axes, operations):
    if operations == [None]:
        return
    require(len(operations) == 2 and None not in operations, "Expected two complementary chambers")
    first, second = operations
    kind, i, j = first
    if kind == "order":
        require(i in axes and j in axes and i != j and second == ["order",j,i],
                "The two orders must cover the whole coefficient domain")
    else:
        require(kind == "upper" and i in axes and j == 1 and second == ["lower",i,1],
                "The two ranges must cover the whole nonnegative axis")


def symmetry_actions():
    indices, directions, pencils, shift, actions = certificate_data()
    mirror = transpose_action(indices, directions, pencils, shift)
    actions = actions + [tuple(mirror[i] for i in g) for g in actions]
    require(len(set(actions)) == 24, "Expected the full stabilizer of the reference")
    return actions


def verified_slice_factors(records, sections):
    result = {}
    for i,record in enumerate(records):
        if record[0] != "factor":
            continue
        _, raw_axes, entries = record
        axes = tuple(raw_axes)
        require(0 < len(axes) <= 5 and axes == tuple(sorted(set(axes))) and
                all(j in range(13) for j in axes), "Invalid proper contact slice")
        factor = polynomial(entries,len(axes))
        require(divides(sections(axes),factor), "The generator must divide the exact proper slice")
        result[i] = axes,factor
    return result


def chamber_generators(records, slice_factors, axes, operation, cost_orbits, proved):
    """Return generators in original variables with strictness and chamber indicators."""
    zero = (0,)*len(axes)
    one = {zero: 1}

    def monomial(*indices):
        require(set(indices) <= set(axes), "Generator axis outside the target slice")
        return {tuple(indices.count(i) for i in axes): 1}

    def principal_factor(center, others):
        require(center in range(3) and others and len(others) == len(set(others)) and
                all(i in range(3) and i != center for i in others), "Invalid principal cost")
        return linear_combination((1,one), *[(-1,monomial(center,i)) for i in others])

    @lru_cache(maxsize=None)
    def generator(index):
        require(0 <= index < len(records), "Invalid generator reference")
        name,*arguments = records[index]

        def child(i):
            require(0 <= i < index, "A generator must refer to previously stored data")
            return generator(i)

        if name == "factor":
            face,factor = slice_factors[index]
            require(set(face) < set(axes) and proved(face), "Expected a proved proper slice")
            return embed(factor,face,axes),True,True
        if name == "star":
            center,others = arguments
            return principal_factor(center,others),True,True
        if name == "square":
            i,j,a,b = arguments
            difference = linear_combination((a,monomial(i)),(-b,monomial(j)))
            return multiply(difference,difference),False,True
        if name == "product":
            left, sl, ul = child(arguments[0])
            right, sr, ur = child(arguments[1])
            return multiply(left,right), sl and sr, ul and ur
        if name == "shrink":
            previous,kind,i,j = arguments
            require(operation == [kind,i,j] and kind in ("order","lower"),
                    "The coefficient decrease requires its defining chamber")
            old, strict, unrestricted = child(previous)
            require(unrestricted, "Substitution requires a chamber-independent generator")
            result = Counter()
            for powers,value in old.items():
                q = list(powers)
                if kind == "order":
                    q[axes.index(j)] += q[axes.index(i)]
                q[axes.index(i)] = 0
                result[tuple(q)] += value
            return {p:v for p,v in result.items() if v},strict,False
        if name == "rescaled":
            previous,center,dropped = arguments
            old, strict, unrestricted = child(previous)
            require(unrestricted and all(p[axes.index(j)] == 0 for p in old for j in dropped),
                    "The projected cost must omit the dropped principal coordinates")
            unit = principal_factor(center,dropped)
            free_degree = lambda p: sum(k for i,k in zip(axes,p) if i >= 3)
            degree = max(map(free_degree,old))
            powers = [one]
            for _ in range(degree):
                powers.append(multiply(powers[-1],unit))
            result = linear_combination(*[(value,multiply({p:1},powers[degree-free_degree(p)]))
                                          for p,value in old.items()])
            return result,strict,True
        if name == "cost":
            kind,x,y,z = arguments
            require((x,y,z) in cost_orbits[kind], "Incorrect symmetry of a unitary cost bound")
            terms = [(1,monomial(y)),(1,monomial(z)),(-1,monomial(x,y,z))]
            if kind != "DCF":
                terms.extend(((1,one),(1,monomial(x)),(1,monomial(y,z))))
            return linear_combination(*terms),kind != "DCF",True
        if name in ("merged_DCF","fractional_DFF"):
            if name == "merged_DCF":
                center,singletons,f = arguments
            else:
                branch,center,singletons,f,g,n,k = arguments
            require(singletons and singletons == sorted(set(singletons)) and
                    all((center,b,f) in cost_orbits["DCF"] for b in singletons),
                    "The singleton merge requires the corresponding DCF bounds")
            s = linear_combination(*[(1,monomial(i)) for i in singletons])
            a, d = monomial(center),monomial(f)
            asd = multiply(a,multiply(s,d))
            if name == "merged_DCF":
                return linear_combination((1,s),(1,d),(-1,asd)),False,True
            require(0 < n < k and ((center,f,g) in cost_orbits["DFF"] or
                    (center,g,f) in cost_orbits["DFF"]), "Incorrect fractional DFF projection")
            e = monomial(g)
            V = linear_combination((k,s),(n,d))
            W = linear_combination((1,V),(-n,asd))
            high = linear_combination((1,one),(1,a))
            pair = multiply(d,e)
            if branch == "cost":
                mid = one
                low = linear_combination((1,one),(-1,a))
            else:
                require(branch == "spectral", "Invalid DFF polynomial")
                a2 = multiply(a,a)
                mid = linear_combination((1,one),(1,a),(1,a2))
                low = linear_combination((1,one),(1,a),(-2,a2))
            first = multiply(high,multiply(W,W))
            second = multiply(mid,multiply(linear_combination((k-n,d),(k,e)),multiply(V,W)))
            third = multiply(low,multiply(pair,multiply(V,V)))
            return linear_combination((k,first),(1,second),(k-n,third)),False,True
        if name == "shifted_CCF":
            a,b,c,f = arguments
            require((a,b,f) in cost_orbits["DCF"] and
                    ((f,b,c) in cost_orbits["CCF"] or (f,c,b) in cost_orbits["CCF"]),
                    "The singleton shift requires both related matrix bounds")
            first = linear_combination((1,one),(1,monomial(b)))
            second = linear_combination((1,one),(1,monomial(c)),(1,monomial(a)))
            coefficient = linear_combination((1,one),(-1,monomial(b,c)),(-1,monomial(a,b)))
            return linear_combination((1,multiply(first,second)),(1,multiply(monomial(f),coefficient))),True,True
        if name == "two_DCF":
            a,left,right,f,g,n,k = arguments
            require(f != g and left and right and left == sorted(set(left)) and
                    right == sorted(set(right)) and set(left).isdisjoint(right) and 0 < n <= k,
                    "Expected disjoint compatible groups and a valid fraction")
            require(all((a,b,f) in cost_orbits["DCF"] for b in left) and
                    all((a,c,g) in cost_orbits["DCF"] for c in right),
                    "Expected a DCF bound for every reserved singleton")
            s = linear_combination(*[(1,monomial(i)) for i in left])
            t = linear_combination(*[(1,monomial(i)) for i in right])
            p,q = monomial(f),monomial(g)
            v = linear_combination((k,s),(n,p))
            w = linear_combination((k,t),(n,q))
            reserved = linear_combination((1,multiply(multiply(s,p),w)),
                                          (1,multiply(multiply(t,q),v)))
            return linear_combination((1,multiply(v,w)),(-n,multiply(monomial(a),reserved))),False,True
        if name in ("CFF","shifted_DFF"):
            if name == "CFF":
                kind,b,f,g,a = arguments
                require((b,f,g) in cost_orbits["CFF"] or (b,g,f) in cost_orbits["CFF"],
                        "Incorrect symmetry of the singleton and two crossed-pair bound")
                if a is not None:
                    require((a,b,f) in cost_orbits["DCF"], "Expected a compatible principal shift")
                transferred = [] if a is None else [a]
            else:
                kind,b,transferred,f,g = arguments
                require((b,f,g) in cost_orbits["DFF"] or (b,g,f) in cost_orbits["DFF"],
                        "Incorrect symmetry of the principal and two crossed-pair bound")
                require(transferred and transferred == sorted(set(transferred)) and
                        all((b,a,f) in cost_orbits["DCF"] for a in transferred),
                        "Expected a compatible DCF bound for every transferred singleton")
            center,first = monomial(b),monomial(f)
            second = linear_combination(*[(1,monomial(i)) for i in [g,*transferred]])
            high = linear_combination((1,one),(1,center))
            if kind == "cost":
                mid = one
                low = linear_combination((1,one),(-1,center))
            else:
                require(kind == "spectral", "Invalid crossed-pair polynomial")
                squared = multiply(center,center)
                mid = linear_combination((1,high),(1,squared))
                low = linear_combination((1,high),(-2,squared))
            pair_sum = linear_combination((1,first),(1,second))
            pair_product = multiply(first,second)
            result = linear_combination((1,high),(1,multiply(mid,pair_sum)),
                                        (1,multiply(low,pair_product)))
            return result,True,True
        raise ValueError("Unknown chamber generator")

    return generator


def verify_identity(factor, terms, axes, operation, generator):
    source = change_coordinates(factor,axes,operation)
    zero = (0,)*len(axes)
    left = Counter({zero: 1})
    right = Counter()
    strict_constant = False
    for index, code, numerator, denominator in terms:
        require(numerator > 0 and denominator > 0, "Expected positive coefficient")
        shift = exponents(code,len(axes))
        coefficient = Fraction(numerator,denominator)
        if index == -1:
            require(shift != zero, "The left multiplier has fixed constant one")
            left[shift] += coefficient
            continue
        poly, strict, _ = generator(index)
        image = change_coordinates(poly,axes,operation)
        for powers,value in image.items():
            right[tuple(i+j for i,j in zip(powers,shift))] += coefficient*value
        strict_constant |= strict and shift == zero
    remainder = linear_combination((1,multiply(source,left)),(-1,right))
    require(all(value >= 0 for value in remainder.values()) and
            (remainder.get(zero,0) > 0 or strict_constant), "Invalid strict positivity identity")


def verify_chambers(sections, known, representative=None, actions=None, *,
                    source=None, expected=None):
    """Return all independently checked contact classes from the exact chamber data."""
    if actions is None:
        actions = symmetry_actions()
    if representative is None:
        def representative(axes):
            return min(tuple(sorted(g[i] for i in axes)) for g in actions)
    cost_orbits = {
        name: {tuple(g[i] for i in labels) for g in actions}
        for name,labels in (("DCF",(0,3,9)),("DFF",(0,9,10)),
                            ("CCF",(9,3,4)),("CFF",(3,9,11)))
    }
    if source is None:
        source = Path(__file__).with_suffix(".json")
    if expected is None:
        expected = {5: 13,6: 34}
    data = json.loads(Path(source).read_text(encoding="utf8"))
    records = data["generators"]
    slice_factors = verified_slice_factors(records,sections)
    # This slice excludes real spectral scores by kernel signature.
    # Its matching polynomial still has nonnegative roots.
    proved = set(known)-{(7,8,9,10,11)}
    outcome = set()
    for ax, raw_factors, branches in data["cases"]:
        axes = tuple(ax)
        require(len(axes) in (5,6) and axes == tuple(sorted(set(axes))) and
                all(i in range(13) for i in axes) and representative(axes) == axes and
                axes not in outcome, "Invalid target support")
        zero = (0,)*len(axes)
        factors = []
        product = {zero: 1}
        degree = 0
        for entries,multiplicity in raw_factors:
            factor = polynomial(entries,len(axes))
            require(type(multiplicity) is int and multiplicity > 0, "Invalid factor multiplicity")
            degree += multiplicity*max(map(sum,factor))
            require(degree <= 9, "Invalid target degree")
            factors.append(factor)
            for _ in range(multiplicity):
                product = multiply(product,factor)
        require(primitive(product) == primitive(sections(axes)), "Incorrect target factorization")
        check_chambers(axes,[operation for operation,_ in branches])
        for operation, cert in branches:
            require(len(cert) == len(factors), "Every factor needs a positivity certificate")
            generator = chamber_generators(records,slice_factors,axes,operation,cost_orbits,
                                           lambda face: representative(face) in proved)
            for factor, terms in zip(factors,cert):
                verify_identity(factor,terms,axes,operation,generator)
        outcome.add(axes)
        proved.add(axes)
    counts = Counter(map(len,outcome))
    require(counts == expected, "Incomplete chamber data")
    sizes = " and ".join(f"{count} {size}-axis" for size,count in sorted(counts.items()))
    print(f"Verified positive chamber certificates for {sizes} classes.")
    return outcome
