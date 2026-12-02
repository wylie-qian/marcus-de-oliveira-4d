"""Check two disjoint mixed cost bounds and a crossed-pair bound on two slices."""

import json
from pathlib import Path

from HoldenSharedSingleton import (
    BASE, N, Ratio, checked_mul, expand, polynomial_map, surviving_monomials,
)
from IsoclinicGlobal import require


CASES = (((0,1,3,4,11,12),1),((0,1,3,6,9,10),0))
REGIONS = {"smallA","smallB","largeB","equalA","small0","small1",
           "low","equal","high_lower","high_upper"}


def coordinates(region):
    x,y,t,h,v,w = (Ratio({BASE**i:1}) for i in range(N))
    if region in ("smallA","smallB"):
        a,b = (x+y)/(1+x+y),y/(1+x+y)
        if region == "smallB":
            a,b = b,a
    else:
        a = Ratio(1) if region == "equalA" else 1+x
        b = y/(a*(1+y))
        if region == "largeB":
            a,b = b,a
    u = 1-a*b
    h1,h2 = t/(1+t+h),h/(1+t+h)
    if region in ("smallA","smallB","largeB","equalA","small0","small1"):
        if region == "small0":
            v = v+h1/(1-h1)
        elif region == "small1":
            w = w+h2/(1-h2)
        return (a,b,u*h1*(1+v)/a,u*h2*(1+w)/a,u*h1*(1+v)/(a*v),u*h2*(1+w)/(a*w))

    excess = a-1
    if region == "low":
        v1,v2 = v/(excess*(1+v)),w
    elif region == "equal":
        v1,v2 = 1/excess,w
    else:
        parameter = a*a/(1+v) if region == "high_lower" else a*a*(1+v)
        v1 = (1+parameter)/excess
        bound = ((1+a)*(1+a*a)+v1)/parameter
        v2 = bound*w/(1+w)
    z1,z2 = 1+v1,1+v2
    return (a,b,u*h1*z1/(a*(z1-h1)),u*h2*z2/(a*(z2-h2)),u*z1/a,u*z2/a)


def verify_disjoint_pairs(sections, actions):
    dcf = {(g[0],g[3],g[9]) for g in actions}
    dff = {(g[0],g[9],g[10]) for g in actions}
    sources = []
    for axes, pivot in CASES:
        require((pivot,axes[2],axes[4]) in dcf and (pivot,axes[3],axes[5]) in dcf and
                (pivot,axes[4],axes[5]) in dff, "The three compatible unitary bounds are required")
        order = (pivot,1-pivot,2,3,4,5)
        sources.append({tuple(p[i] for i in order):v for p,v in sections(axes).items()})
    data = json.loads(Path(__file__).with_name("disjoint-pair-maps.json").read_text())
    maps = polynomial_map(data["polynomials"])
    remaining = set(REGIONS)
    for region,indices in data["charts"]:
        require(region in remaining and len(indices) == N, "Unexpected disjoint-pair chamber")
        remaining.remove(region)
        coords = [(maps[i],maps[j]) for i,j in indices]
        for expected,(num,den) in zip(coordinates(region),coords):
            require(checked_mul(expected.n,den) == checked_mul(expected.d,num),
                    "Incorrect disjoint-pair chart map")
        for source in sources:
            result = expand(source,coords,(0,1,2,3,4,5))
            require(all(v>0 for v in result.values()), "A disjoint-pair coefficient is negative")
            surviving_monomials(result,coords)
    require(not remaining, "Missing disjoint-pair chamber")
    print("Verified all ten disjoint-pair chambers for both six-axis restrictions.")
    return {axes for axes,_ in CASES}
