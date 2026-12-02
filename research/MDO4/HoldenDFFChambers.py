"""Check DCF and DFF projections on three two-principal six-axis supports."""

from collections import Counter
from functools import lru_cache

from HoldenFiveCycles import add, multiply, scale
from HoldenHarmonicProjection import harmonic_substitution, verify_principal_chart
from HoldenPrincipalProjection import opposite_facets
from HoldenTangent import section
from HoldenTriples import BLOCKS, block_directions
from IsoclinicGlobal import CONTACTS, require
from IsoclinicGlobalClassical import certificate_data


CASES = ((0,1,3,7,9,10),(0,1,3,8,9,10),(0,1,3,9,10,12))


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


def verify_low_middle(poly, pivot, crossed, region):
    require(min(poly.values()) >= 0, "A low or middle chamber has a negative coefficient")
    zero_sets = ((pivot,crossed),) if region == 0 else ((pivot,),(crossed,))
    for zero in zero_sets:
        require(any(value > 0 and all(not p[i] for i in zero) for p,value in poly.items()),
                "Strict positivity must hold when a permitted parameter vanishes")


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
        projected = harmonic_substitution(polynomial,2,pivot,single,first)
        for cell in opposite_facets(2)+[1]:
            verify_principal_chart(projected,2,cell)
        for region in (0,1):
            verify_low_middle(large_chart(polynomial,2,pivot,single,first,second,region),
                              pivot,first,region)
        high = large_chart(polynomial,2,pivot,single,first,second,2)
        lower = {p:v for p,v in high.items() if not p[extra]}
        moved = {tuple(k+int(j==extra) for j,k in enumerate(p)):v for p,v in lower.items()}
        require(all(value >= 0 for value in add(high,scale(lower,-1),scale(moved,-1)).values()),
                "The high chamber must dominate its positive five-axis restriction")
    print("Verified DCF and DFF budget charts for three two-principal six-axis supports.")
    return set(CASES)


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
