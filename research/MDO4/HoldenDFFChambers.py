"""Check DCF and DFF projections on five six-axis supports."""

from collections import Counter
from functools import lru_cache
from math import comb

from HoldenFiveCycles import add, multiply, scale
from HoldenHarmonicProjection import harmonic_substitution, verify_principal_chart
from HoldenPrincipalProjection import opposite_facets
from HoldenTangent import section
from HoldenTriples import BLOCKS, block_directions
from IsoclinicGlobal import CONTACTS, PERMS, exceptional_value, require
from IsoclinicGlobalClassical import certificate_data


CASES = ((0,1,3,7,9,10),(0,1,3,8,9,10),(0,1,3,9,10,12))
THREE_PRINCIPAL_CASE = (0,1,2,3,7,8)
DOUBLE_DCF_CASE = (0,1,3,9,10,11)


def clear_denominators(poly, factors, substitutions):
    one = {(0,)*len(substitutions):1}
    names = tuple(factors)
    exponents = {p: tuple(sum(forms.get(name,0)*k for forms,k in zip(substitutions,p))
                          for name in names) for p in poly}
    clearing = tuple(max(0,-min(p[j] for p in exponents.values())) for j in range(len(names)))

    @lru_cache(maxsize=None)
    def power(name,k):
        return one if not k else multiply(power(name,k-1),factors[name])

    @lru_cache(maxsize=None)
    def expanded(indices):
        result = one
        for name,k in zip(names,indices):
            if k:
                result = multiply(result,power(name,k))
        return result

    result = Counter()
    for p,value in poly.items():
        cleared = tuple(i+j for i,j in zip(exponents[p],clearing))
        for powers,weight in expanded(cleared).items():
            result[powers] += value*weight
    return {p:v for p,v in result.items() if v}


def large_chart(poly, n, pivot, single, first, second, region):
    """Substitute the selected chart and clear only the positive denominators."""
    dimension = len(next(iter(poly)))
    unit = tuple({tuple(int(i==j) for j in range(dimension)):1} for i in range(dimension))
    one = {(0,)*dimension:1}
    s = unit[pivot]
    a = add(one,s)
    total = add(one,*(unit[i] for i in range(n) if i != pivot))
    factors = {"a": a, "total": total}
    substitutions = [{} for _ in range(dimension)]
    substitutions[pivot]["a"] = 1
    for i in range(dimension):
        if i != pivot:
            factors[f"x{i}"] = unit[i]
            substitutions[i][f"x{i}"] = 1
        if i < n and i != pivot:
            substitutions[i].update({"a": -1, "total": -1})
    for i in (single,first,second):
        substitutions[i]["total"] = -1

    z, y, w = unit[first], unit[single], unit[second]
    if region == 0:
        factors["z"] = add(one,z)
        substitutions[first] = {"a": -1, "total": -1, "z": -1}
    elif region == 1:
        factors.update({"top": add(a,z),"bottom": add(s,z),"y": add(one,y)})
        substitutions[single] = {"total": -1, "a": -1, "top": 1, "y": -1}
        substitutions[first] = {"total": -1, "a": -1, "top": 1, "bottom": -1}
    else:
        require(region == 2, "Unexpected crossed-pair chamber")
        factors.update({"z": add(one,z), "s": s, "az": add(one,multiply(a,z)),
                        "y": add(one,y), "w": add(one,w), "aw": add(multiply(a,a),z)})
        substitutions[single] = {"total": -1, "z": 1, "az": -1, "y": -1}
        substitutions[first] = {"total": -1, "z": 1, "s": -1}
        substitutions[second] = {"total": -1, "aw": 1, "s": -1, f"x{first}": -1, "w": -1}

    return clear_denominators(poly,factors,substitutions)


def verify_positive_coefficients(poly, zero_sets):
    require(min(poly.values()) >= 0, "A budget chart has a negative coefficient")
    for zero in zero_sets:
        require(any(value > 0 and all(not p[i] for i in zero) for p,value in poly.items()),
                "Strict positivity must hold when a permitted parameter vanishes")


def verify_dff_charts(poly, n, pivot, single, first, second):
    projected = harmonic_substitution(poly,n,pivot,single,first)
    for cell in opposite_facets(n)+[i for i in range(n) if i != pivot]:
        verify_principal_chart(projected,n,cell)
    for region in (0,1):
        zero_sets = ((pivot,first),) if region == 0 else ((pivot,),(first,))
        verify_positive_coefficients(large_chart(poly,n,pivot,single,first,second,region),zero_sets)
    return large_chart(poly,n,pivot,single,first,second,2)


def verify_high_split(poly, pivot, first, second):
    # Positive powers of omega already have nonnegative coefficients.
    require(all(v >= 0 for p,v in poly.items() if p[second]),
            "A positive power of the DFF slack has a negative coefficient")
    boundary = {p:v for p,v in poly.items() if not p[second]}
    degree = max(p[first] for p in boundary)
    # In the boundary coefficient use lambda = (1+s)/(1+v) or (1+s)(1+v).
    for reciprocal in (True,False):
        result = Counter()
        for p,value in boundary.items():
            e = p[first]
            power = degree-e if reciprocal else e
            for i in range(power+1):
                for k in range(e+1):
                    q = list(p)
                    q[first] = i
                    q[pivot] += k
                    result[tuple(q)] += value*comb(power,i)*comb(e,k)
        require(min(result.values()) >= 0, "The split DFF boundary has a negative coefficient")
        require(any(v > 0 and not p[first] for p,v in result.items()),
                "Strict positivity is needed on the shared boundary lambda = a")


def double_dcf_chart(poly, mode, principal, region):
    """The two DCF bounds share the reciprocal p of the scaled singleton."""
    dimension = len(DOUBLE_DCF_CASE)
    one = {(0,)*dimension:1}
    units = [{tuple(int(i==j) for j in range(dimension)):1} for i in range(dimension)]
    minor = 1-principal
    active, passive = (3,5) if principal == 0 else (5,3)
    s, t, v = units[principal], units[minor], units[2]
    a, total, top = add(one,s), add(one,t), add(one,v)
    square_total = multiply(multiply(a,a),total)
    factors = {f"x{i}": p for i,p in enumerate(units)}
    factors.update(a=a,total=total,top=top,active=add(one,units[active]),
                   passive=add(one,units[passive]))
    substitutions = [{f"x{i}":1} for i in range(dimension)]
    slack_minor = f"x{minor}"

    if mode == "small":
        factors["slack"] = add(square_total,scale(one,-1))
        substitutions[principal] = {"a":-1}
        substitutions[minor] = {"a":-1,"total":-1}
        if region == 0:
            substitutions[2] = {"slack":1,"a":-1,"total":-1,"top":-1}
        elif region == 1:
            factors["y"] = add(one,multiply(total,v))
            substitutions[2] = {"slack":1,"top":1,"a":-1,"y":-1}
            substitutions[active] = {"slack":1,"top":1,"a":-1,"active":-1,slack_minor:-1}
        else:
            factors["z"] = add(t,multiply(total,v))
            substitutions[2] = {"slack":1,"top":1,"a":-1}
            substitutions[active] = {"slack":1,"top":1,"a":-1,"z":-1,"active":-1}
            substitutions[passive] = {"slack":1,"top":1,"a":-1,"x2":-1,"passive":-1}
    else:
        substitutions[principal] = {"a":1}
        substitutions[minor] = {slack_minor:1,"a":-1,"total":-1}
        difference = add(square_total,scale(t,-1))
        if region == 0:
            if mode == "truncated":
                factors["z"] = add(s,units[active])
                substitutions[2] = {"total":-1,"top":-1}
                substitutions[active] = {"total":-1,"z":-1}
            else:
                factors["y"] = add(a,v)
                substitutions[2] = {"total":-1,"y":-1}
        elif region == 1:
            if mode == "truncated":
                a_total = multiply(a,total)
                factors["y"] = add(t,multiply(a_total,v))
                factors["z"] = add(difference,multiply(multiply(s,a_total),v))
            else:
                factors["y"] = add(t,multiply(square_total,v))
                factors["z"] = difference
            substitutions[2] = {"a":1,"top":1,"y":-1}
            substitutions[active] = {"a":1,"top":1,"z":-1,"active":-1}
        else:
            factors["z"] = add(difference,multiply(square_total,v))
            substitutions[2] = {"a":1,"top":1,slack_minor:-1}
            substitutions[active] = {"a":1,"top":1,"z":-1,"active":-1}
            substitutions[passive] = {"a":1,"top":1,slack_minor:-1,"x2":-1,"passive":-1}
    return clear_denominators(poly,factors,substitutions)


def verify_double_dcf_case(poly):
    pivot, single, first, second = (DOUBLE_DCF_CASE.index(i) for i in (0,3,9,10))
    verify_high_split(large_chart(poly,2,pivot,single,first,second,2),pivot,first,second)
    for mode,principal in (("truncated",0),("large",1),("small",0),("small",1)):
        minor = 1-principal
        if mode == "truncated":
            boundaries = (((principal,2),(first,2)),((principal,2),),((principal,),))
        elif mode == "large":
            boundaries = (((principal,2),),((principal,2),),((principal,),))
        else:
            boundaries = (((principal,2),(minor,2)),((principal,2),),((principal,),(minor,)))
        for region,zero_sets in enumerate(boundaries):
            verify_positive_coefficients(double_dcf_chart(poly,mode,principal,region),zero_sets)


def verify_budget_relabel(relabel, original_axes, moved_axes):
    inverse = tuple(relabel.index(i) for i in range(4))
    require(all(exceptional_value(p,1) ==
                exceptional_value(tuple(relabel[p[i]] for i in inverse),1) for p in PERMS),
            "The relabeling must preserve the exceptional direction")
    for original,moved in zip(original_axes,moved_axes):
        require(tuple(tuple(sorted(relabel[i] for i in subset)) for subset in BLOCKS[original])
                == BLOCKS[moved], "The relabeling must preserve the stated budget bounds")


def verify_dff_cases(sections):
    require(tuple(CONTACTS[i] for i in (0,1,3,9,10)) ==
            ("2143","3412","1423","4312","3421"), "Incorrect retained five-axis labels")
    require(tuple(BLOCKS[i] for i in (0,3,9,10)) ==
            (((0,1),(0,1)), ((0,),(0,)), ((0,2),(0,3)), ((0,2),(1,2))),
            "The chart needs the stated DCF and DFF blocks")
    for axes in CASES:
        polynomial = sections(axes)
        pivot, single, first, second = (axes.index(i) for i in (0,3,9,10))
        extra = next(i for i, axis in enumerate(axes) if axis not in (0,1,3,9,10))
        high = verify_dff_charts(polynomial,2,pivot,single,first,second)
        lower = {p:v for p,v in high.items() if not p[extra]}
        moved = {tuple(k+int(j==extra) for j,k in enumerate(p)):v for p,v in lower.items()}
        require(all(value >= 0 for value in add(high,scale(lower,-1),scale(moved,-1)).values()),
                "The high chamber must dominate its positive five-axis restriction")

    triple = (2,3,7,8)
    verify_budget_relabel((0,3,1,2),(0,3,9,10),triple)
    axes = THREE_PRINCIPAL_CASE
    pivot, single, first, second = (axes.index(i) for i in triple)
    high = verify_dff_charts(sections(axes),3,pivot,single,first,second)
    verify_high_split(high,pivot,first,second)

    verify_budget_relabel((0,2,3,1),(0,3,9),(1,3,11))
    verify_double_dcf_case(sections(DOUBLE_DCF_CASE))
    print("Verified DCF and DFF budget charts for five six-axis supports.")
    return {*CASES,THREE_PRINCIPAL_CASE,DOUBLE_DCF_CASE}


def verify():
    indices, vectors, pencils, shift, _ = certificate_data()
    vectors, pencils = block_directions(indices,vectors,pencils)

    def sections(axes):
        selected = (0,*(i+1 for i in axes))
        _, _, polynomial = section([vectors[i] for i in selected],[pencils[i] for i in selected],shift)
        return polynomial

    return verify_dff_cases(sections)


if __name__ == "__main__":
    verify()
