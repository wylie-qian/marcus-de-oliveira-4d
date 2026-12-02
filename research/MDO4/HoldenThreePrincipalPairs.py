"""Project a crossed pair after removing the other two principal costs."""

from collections import Counter
from functools import lru_cache
from math import comb

from HoldenFourAxes import multinomial_terms
from HoldenPrincipalProjection import large_monomial, opposite_facets, simplex_monomial
from IsoclinicGlobal import require


AXES = (0,1,2,7,8,9)


@lru_cache(maxsize=None)
def pair_monomial(principal, total, d_degree, e_degree, d, e, region):
    # Three parameters are s=c-1, the position z of the first pair root,
    # and the parameter v for the second pair coefficient.
    result = Counter()
    if region in ("low","equal"):
        for s in range(principal+1):
            coefficient = comb(principal,s)
            if region == "equal":
                result[s+d_degree-d,0,e] = coefficient
            else:
                for z in range(d_degree-d+1):
                    result[s+d_degree-d,z+d,e] = coefficient*comb(d_degree-d,z)
        return result
    require(region == "high", "Unknown crossed-pair region")
    # d'=(1+z)/s, e'=((1+s)^2+z)v/[sz(1+v)].
    for k in range(e+1):
        p = principal+2*(e-k)
        for s in range(p+1):
            for z in range(d+1):
                value = comb(e,k)*comb(p,s)*comb(d,z)
                for v in range(e_degree-e+1):
                    result[s+total-d-e,z+e_degree-e+k,v+e] += value*comb(e_degree-e,v)
    return result


def verify_three_regions(poly):
    principal = max(p[0]+p[1] for p in poly)
    degree = max(p[0]+p[1]+p[3]+p[4] for p in poly)
    total = max(p[3]+p[4] for p in poly)
    d_degree, e_degree = (max(p[i] for p in poly) for i in (3,4))
    for region in ("low","equal","high"):
        result = Counter()
        for (a,b,c,d,e,f),value in poly.items():
            row = pair_monomial(principal+c-a-b,total,d_degree,e_degree,d,e,region)
            for (i,j),factor in multinomial_terms(degree-a-b-d-e,2):
                for (s,z,v),k in row.items():
                    result[a+i,b+j,s,z,v,f] += value*factor*k
        if region == "high":
            # The constant slice multiplied by (1+f) is a strict lower bound.
            base = {p:v for p,v in result.items() if p[-1] == 0}
            for p,v in base.items():
                result[p] -= v
                result[p[:-1]+(1,)] -= v
        require(min(result.values()) >= 0, "Incorrect crossed-pair projection")


def verify_three_principal_pairs(sections, known, canonical, actions):
    require(canonical(AXES[:-1]) in known, "The five-axis deletion must be strictly positive")
    require(any(g[0] == 2 and {g[9],g[10]} == {7,8} for g in actions),
            "The pivot must share the two specified crossed minors")
    poly = sections(AXES)
    degree = max(sum(p[:3]) for p in poly)
    for region in opposite_facets(3)+[0,1,2]:
        result = Counter()
        for p,v in poly.items():
            if isinstance(region,int):
                row = large_monomial(p[:3],degree,region)
            else:
                row = simplex_monomial(p[:3],degree,region)
            for q,k in row.items():
                # The last large chamber is examined here only at c=1.
                if region != 2 or q[2] == 0:
                    result[q+p[3:]] += v*k
        require(min(result.values()) >= 0, "Incorrect unrestricted principal region")
    verify_three_regions(poly)
    print("Verified the crossed-pair threshold and the five-axis lower bound "
          "for the three-principal six-axis restriction.")
    return AXES
