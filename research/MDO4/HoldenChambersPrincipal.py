"""Verify the merged DCF and shifted CCF charts of the last three-principal slice."""

from collections import Counter
from functools import lru_cache
from math import comb

from HoldenChambers import symmetry_actions
from HoldenFiveCycles import add, monomials, multiply
from HoldenHarmonicProjection import expand_slack
from HoldenPrincipalProjection import large_monomial, opposite_facets, simplex_monomial
from HoldenTangent import section
from HoldenTriples import block_directions, transpose_action
from IsoclinicGlobal import CONTACTS, require
from IsoclinicGlobalClassical import certificate_data


AXES = (0, 1, 2, 3, 4, 9)
SHIFTS = ("low", "equal", "high", "large_singleton")


def rescale(polynomial):
    result = Counter()
    for powers, value in polynomial.items():
        for shift, weight in expand_slack(3, 0, sum(powers[3:])).items():
            principal = tuple(i+j for i,j in zip(powers[:3],shift))
            result[principal+powers[3:]] += value*weight
    return {p:v for p,v in result.items() if v}


def harmonic_chart(polynomial):
    """Use h=u*t/(a*(1+t)), d+e=h*(1+r) and f=h*(1+r)/r."""
    degree = max(sum(p[3:]) for p in polynomial)
    singleton_degree = max(p[3]+p[4] for p in polynomial)
    crossed_degree = max(p[5] for p in polynomial)
    result = Counter()
    for p,value in polynomial.items():
        singletons = p[3]+p[4]
        used = sum(p[3:])
        for shift,weight in expand_slack(3,0,used).items():
            a,b,c = (i+j for i,j in zip(p[:3],shift))
            for t in range(degree-used+1):
                for r in range(used+1):
                    for z in range(singleton_degree-singletons+1):
                        powers = (a+degree-used,b,c,used+t,r+crossed_degree-p[5],z+p[3])
                        factor = comb(degree-used,t)*comb(used,r)*comb(singleton_degree-singletons,z)
                        result[powers] += value*weight*factor
    return {p:v for p,v in result.items() if v}


def ccf_maps(chamber):
    """Return positive numerators and denominators for (D,E,F) in a,x,y,z."""
    def m(words):
        return monomials("axyz", words)

    if chamber == "large_singleton":
        e,d = m("1 y"),m("1 x y")
        center = m("1 a y")
        product_minus_one = add(m("x y"),multiply(m("a y"),d))
        numerator = multiply(multiply(add(m("1"),d),add(m("1"),center)),m("z"))
        denominator = multiply(product_minus_one,m("1 z"))
        return ((d,m("1")),(e,m("1")),(numerator,denominator))

    w = m("1 y")
    center = m("a ay y")
    e = (m("y"),w)
    if chamber == "low":
        return ((multiply(m("x"),w),multiply(center,m("1 x"))),e,(m("z"),m("1")))
    if chamber == "equal":
        return ((w,center),e,(m("z"),m("1")))
    require(chamber == "high", "Incorrect shifted CCF chamber")
    d = multiply(m("1 x"),w)
    numerator = multiply(multiply(add(center,d),add(w,center)),m("z"))
    denominator = multiply(multiply(center,w),m("x xz"))
    return ((d,center),e,(numerator,denominator))


def ccf_chart(polynomial, chamber):
    """Substitute the CCF chart and clear its positive denominators."""
    one = {(0,)*4:1}
    max_degrees = [max(p[j] for p in polynomial) for j in (3,4,5)]
    rows = []
    for degree,(num,den) in zip(max_degrees,ccf_maps(chamber)):
        numerator,denominator = [one],[one]
        for _ in range(degree):
            numerator.append(multiply(numerator[-1],num))
            denominator.append(multiply(denominator[-1],den))
        rows.append([multiply(numerator[k],denominator[degree-k]) for k in range(degree+1)])

    @lru_cache(maxsize=None)
    def free_terms(d,e,f):
        return multiply(multiply(rows[0][d],rows[1][e]),rows[2][f])

    result = Counter()
    for (a,b,c,d,e,f),value in polynomial.items():
        for (i,x,y,z),weight in free_terms(d,e,f).items():
            result[(a+i,b,c,x,y,z)] += value*weight
    return {p:v for p,v in result.items() if v}


def verify_principal_chart(polynomial, cell):
    degree = max(sum(p[:3]) for p in polynomial)

    @lru_cache(maxsize=None)
    def monomial(powers):
        terms = (large_monomial(powers,degree,cell) if isinstance(cell,int)
                 else simplex_monomial(powers,degree,cell))
        return [(encode(p),v) for p,v in terms.items()]

    # The key packs separate coordinates in j-bit fields. Bounds are chosen from
    # the degrees on the two disjoint groups, so no monomial products can carry.
    bits = max(3*degree,max(max(p[3:]) for p in polynomial)).bit_length()+1

    def encode(powers):
        a,b,c = powers
        return (a << (2*bits))+(b << bits)+c

    result = {}
    for powers,value in polynomial.items():
        suffix = encode(powers[3:]) << (3*bits)
        for prefix,weight in monomial(powers[:3]):
            key = suffix+prefix
            result[key] = result.get(key,0)+value*weight
    require(min(result.values()) >= 0, "A principal chart has a negative coefficient")


def verify_principal_singletons(sections, known, representative=None, actions=None):
    if actions is None:
        actions = symmetry_actions()
    if representative is None:
        def representative(axes):
            return min(tuple(sorted(g[i] for i in axes)) for g in actions)
    require(AXES[:5] in known and AXES[:3] in known,
            "The strict constant test needs both proper-slice certificates")
    require(representative(AXES) == AXES and
            tuple(CONTACTS[i] for i in AXES) ==
            ("2143", "3412", "4321", "1423", "3241", "4312"),
            "Incorrect positive axes")
    symmetries = {tuple(g[i] for i in AXES) for g in actions}
    require((0,2,1,3,4,9) in symmetries and (0,1,2,4,3,9) in symmetries,
            "The two principal and two singleton exchanges must be independent")

    polynomial = sections(AXES)
    verify_principal_chart(harmonic_chart(polynomial),0)
    projected = rescale(polynomial)
    facets = opposite_facets(3)
    for chamber in SHIFTS:
        changed = ccf_chart(projected,chamber)
        for cell in (facets[0],facets[1],facets[-1],1):
            verify_principal_chart(changed,cell)
    print("Verified the merged DCF region and all 16 shifted CCF principal charts.")
    return AXES


def verify():
    indices,vectors,pencils,shift,actions = certificate_data()
    mirror = transpose_action(indices,vectors,pencils,shift)
    actions = actions + [tuple(mirror[i] for i in g) for g in actions]
    vectors,pencils = block_directions(indices,vectors,pencils)
    positions = (0,*(i+1 for i in AXES))
    _,_,q = section([vectors[i] for i in positions],[pencils[i] for i in positions],shift)

    def sections(axes):
        require(axes == AXES, "Incorrect local interpolation support")
        return q

    # The proper slices use the three-principal and existing five-axis proofs.
    return verify_principal_singletons(sections,{AXES[:3],AXES[:5]},actions=actions)


if __name__ == "__main__":
    verify()
