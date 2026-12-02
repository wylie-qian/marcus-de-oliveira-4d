"""Verify the large central-singleton part of the final mixed contact class."""

import json
from pathlib import Path

from HoldenSharedSingleton import (
    BASE, N, Ratio, checked_mul, expand, polynomial_map, surviving_monomials,
)
from IsoclinicGlobal import require


AXES = (0,1,3,4,9,11)
LOWER = {("lower",i) for i in range(8)}
UPPER = {("upper",i) for i in (0,1,3,4,6,7)}
SPLIT = {("split",a,b) for a in range(3) for b in range(2)} | {("split",3,2)}


def lower_principals(i, x, y, C):
    if i <= 2:
        a = x/(1+x)
    elif i == 3:
        b = 1+y
        return x/(b*(1+x)),b
    elif i <= 6:
        a = 1+(C-1)*x/(1+x)
    else:
        a = C+x
        return a,y/(a*(1+y))
    if i in (0,4):
        b = y/(C*(1+y))
    elif i in (1,5):
        b = 1/C
    elif i == 2:
        b = (1+C*y)/(C*(1+y))
    else:
        b = (a+C*y)/(a*C*(1+y))
    return a,b


def coordinates(key):
    x,y,k,h,r,w = (Ratio({BASE**i:1}) for i in range(N))
    C = 2+k
    if key[0] == "lower":
        i = key[1]
        a,b = lower_principals(i,x,y,C)
        L = C+a
        cut = (1+L)*(1+L)/(C*L-1)
        xi = cut/(1+h)
        E = 1+(1+xi)/L
        D = C*r/(1+r)
        capped = i in (2,3,6)
    else:
        if key[0] == "upper":
            ai,bi = divmod(key[1],3)
            a = (x/(C*(1+x)),1/C,1/C+x/(1+x))[ai]
            b = (y/(C*(1+y)),1/C)[bi]
            capped = False
        else:
            _,ai,bi = key
            a = (x/(C*(1+x)),1/C,(1+C*x)/(C*(1+x)),1+x/(C*(1+x)))[ai]
            b = ((1+C*y)/(C*(1+y)),(a+y)/(a*(1+y)),(a+C*y)/(a*C*(1+y)))[bi]
            capped = True
        t = (1/C-a+C*h)/(1+h) if ai == 0 else C*h/(1+h)
        E = (1+C)*(1+a+t)/(C*(a+t)-1)
        D = t*r/(1+r)
    F = C*w/((b*C-1)*(1+w)) if capped else w
    u = 1-a*b
    return (a,b,u*C,u*D,u*E,u*F)


def verify_mixed_tail(sections, actions):
    dcf = {(g[0],g[3],g[9]) for g in actions}
    require({(0,3,9),(1,3,11),(0,4,9)} <= dcf,
            "Missing compatible unitary root inequalities")
    data = json.loads(Path(__file__).with_name("mixed-tail-maps.json").read_text())
    maps = polynomial_map(data["polynomials"])
    remaining = LOWER | UPPER | SPLIT
    source = sections(AXES)
    for key,indices in data["charts"]:
        key = tuple(key)
        require(key in remaining and len(indices) == N, "Unexpected mixed-tail chart")
        remaining.remove(key)
        coords = [(maps[i],maps[j]) for i,j in indices]
        for expected,(num,den) in zip(coordinates(key),coords):
            require(checked_mul(expected.n,den) == checked_mul(expected.d,num),
                    "Incorrect reduced rational map")
        result = expand(source,coords,(0,1,2,3,4,5))
        require(all(v>0 for v in result.values()), "A mixed-tail coefficient is negative")
        surviving_monomials(result,coords)
    require(not remaining, "Missing mixed-tail chamber")
    print("Verified 21 large-singleton charts for the final mixed class.")
