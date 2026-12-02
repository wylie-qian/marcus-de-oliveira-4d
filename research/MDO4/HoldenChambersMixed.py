"""Exact charts for the central-singleton and crossed-pair support class."""

from pathlib import Path
import json

from HoldenChambers import symmetry_actions
from HoldenSharedSingleton import BASE, Ratio, checked_mul, expand, polynomial_map
from HoldenTangent import section
from HoldenTriples import block_directions, transpose_action
from IsoclinicGlobal import CONTACTS, require
from IsoclinicGlobalClassical import certificate_data


AXES = (0, 1, 3, 4, 9, 11)
ANCHOR = (0, 1, 3, 4, 9)
HIGH_PRINCIPAL = ("ll", "lE", "El", "EE", "lh1", "lh2", "Eh", "hl1", "hl2", "hE", "hh")
SMALL_A = ("ll", "lE", "lh1", "lh2")
UNIT_A = ("El", "EE", "Eh")
BIG_B = ("lh1", "lh2", "Eh", "hh")


def chart_keys():
    for principal in range(4):
        for sign in ("low", "equal", "high"):
            yield ("small", principal, sign)
    for principal in range(3):
        for cap in ("low", "equal", "high") if principal != 2 else ("large",):
            for side in ("low", "equal"):
                yield ("early", principal, cap, side)
    for principal in range(8):
        yield ("ordered", principal)
        for side in ("low", "equal"):
            yield ("middle", principal, side)
    for principal in HIGH_PRINCIPAL:
        for side in ("low", "equal", "high") if principal in SMALL_A else ("high",):
            yield ("late", principal, side)


def chart_coordinates(key, variables):
    x,y,v,t,r,w = variables

    def ratio(parameter):
        return parameter/(1+parameter)

    kind, principal, *cases = key
    if kind == "small":
        if principal < 2:
            a,b = (x+y)/(1+x+y),y/(1+x+y)
        else:
            a = 1+x
            b = y/(a*(1+y))
        if principal % 2:
            a,b = b,a
        C = ratio(t)
        L = C+a
        match cases[0]:
            case "low":
                D,E = ratio(v)/L,r
            case "equal":
                D,E = 1/L,r
            case "high":
                D = (1+v)/L
                E = (1+D)*(1+L)*ratio(r)/v
        F = w
    elif kind == "early":
        if principal == 0:
            a,b = ratio(x),ratio(y)
        elif principal == 1:
            a = 1+x
            b = ratio(y)/a
        else:
            b = 1+y
            a = ratio(x)/b
        cap, side = cases
        if cap == "low":
            C,F = (b+t)/(b*(1+t)),w
        elif cap == "equal":
            C,F = 1/b,w
        elif cap == "high":
            C = (1+t)/b
            F = C*ratio(w)/t
        else:
            C = 1+t
            F = C*ratio(w)/(b*C-1)
        L = C+a
        E = (1+L)/L
        if side == "low":
            E = E*ratio(v)
        D = r
    elif kind in ("ordered", "middle"):
        C = 1+v if kind == "ordered" else 1+ratio(v)
        if principal in (0,1,2):
            a = ratio(x)
        elif principal == 3:
            a = ratio(x)/(1+y)
        elif principal in (4,5,6):
            a = 1+(C-1)*ratio(x)
        else:
            a = C+x
        if principal in (0,4):
            b = ratio(y)/C
        elif principal in (1,5):
            b = 1/C
        elif principal == 2:
            b = (1+C*y)/(C*(1+y))
        elif principal == 3:
            b = 1+y
        elif principal == 6:
            b = (a+C*y)/(a*C*(1+y))
        else:
            b = ratio(y)/a
        F = C*ratio(w)/(b*C-1) if principal in (2,3,6) else w
        L = C+a
        if kind == "ordered":
            D = C+t
            E = (1+D)*(1+L)*ratio(r)/(D*L-1)
        else:
            E = 1+1/C if cases[0] == "equal" else 1+1/L+a*ratio(t)/(C*L)
            D = C*ratio(r)
    else:
        require(kind == "late", "Unknown mixed budget chart")
        C = 1+ratio(v)
        C2 = C*C

        def between(parameter):
            return 1+(C2-1)*ratio(parameter)

        match principal:
            case "ll": A,B = ratio(x),ratio(y)
            case "lE": A,B = ratio(x),1
            case "El": A,B = 1,ratio(y)
            case "EE": A,B = 1,1
            case "lh1": A,B = ratio(x),between(y)
            case "lh2":
                B = C2+y
                A = C2*ratio(x)/B
            case "Eh": A,B = 1,between(y)
            case "hl1": A,B = between(x),ratio(y)
            case "hl2":
                A = C2+x
                B = C2*ratio(y)/A
            case "hE": A,B = between(x),1
            case "hh":
                A = between(x)
                B = 1+(C2/A-1)*ratio(y)
        a,b = A/C,B/C
        F = C*ratio(w)/(B-1) if principal in BIG_B else w
        E = 1+1/C
        if cases[0] in ("low", "equal"):
            D = (1-A)/C
            if cases[0] == "low":
                D = D*ratio(t)
            E = E+r
        else:
            if principal in SMALL_A or principal in UNIT_A:
                h = (C2+A-1)*ratio(t)
                D = (1-A+h)/C
            else:
                D = C*ratio(t)
                h = A-1+C*D
            E = E+(1+C)*(1+C)*ratio(r)/(C*h)
    unit = 1-a*b
    return (a,b,unit*C,unit*D,unit*E,unit*F)


def verify_mixed_chambers(sections, known, representative=None, actions=None):
    """Check every chart outside the large-central late reversed region."""
    if actions is None:
        actions = symmetry_actions()
    if representative is None:
        def representative(axes):
            return min(tuple(sorted(g[i] for i in axes)) for g in actions)
    require(representative(ANCHOR) in known, "The crossed-axis deletion must be positive")
    require(tuple(CONTACTS[i] for i in AXES) == ("2143","3412","1423","3241","4312","2341"),
            "Incorrect labels for the two-singleton crossed-pair slice")
    dcf = {(g[0],g[3],g[9]) for g in actions}
    require({(0,3,9),(0,4,9),(1,3,11)} <= dcf, "Expected all three compatible DCF bounds")
    data = json.loads(Path(__file__).with_suffix(".json").read_text(encoding="utf8"))
    polynomials = polynomial_map(data["polynomials"])
    variables = tuple(Ratio({BASE**i:1}) for i in range(len(AXES)))
    remaining = set(chart_keys())
    q = sections(AXES)
    for chart, pairs in data["charts"]:
        key = tuple(chart)
        require(key in remaining and len(pairs) == len(AXES), "Invalid or repeated mixed chart")
        remaining.remove(key)
        coords = [(polynomials[i],polynomials[j]) for i,j in pairs]
        for expected,(num,den) in zip(chart_coordinates(key,variables),coords):
            expected = Ratio(expected)
            require(checked_mul(expected.n,den) == checked_mul(expected.d,num), "Incorrect rational chart")
        crossed = BASE**5
        require(all(p < crossed for num,den in coords[:-1] for poly in (num,den) for p in poly),
                "The crossed deletion must preserve the other coordinates")
        num,den = coords[-1]
        require(all(p >= crossed for p in num), "The final crossed axis must vanish at w=0")
        constant_denominator = {p:v for p,v in den.items() if p < crossed}
        require(den == constant_denominator or
                den == constant_denominator | {p+crossed:v for p,v in constant_denominator.items()},
                "The crossed deletion may only remove the factor 1+w")
        require(key[0] != "small" or den == constant_denominator,
                "The small singleton charts must leave the crossed coefficient free")
        # Substitute the simpler principal coordinates before the larger CCF maps.
        changed = expand(q,coords,(4,3,5,2,1,0))
        require(changed and all(v > 0 for v in changed.values()), "Negative transformed spectral coefficient")
    require(not remaining, "Missing mixed budget chart")
    print("Verified 69 mixed CCF and DCF charts.")


def verify():
    indices,vectors,pencils,shift,actions = certificate_data()
    mirror = transpose_action(indices,vectors,pencils,shift)
    actions = actions + [tuple(mirror[i] for i in g) for g in actions]
    vectors,pencils = block_directions(indices,vectors,pencils)
    take = (0,*(i+1 for i in AXES))
    _,_,q = section([vectors[i] for i in take],[pencils[i] for i in take],shift)

    def sections(axes):
        require(axes == AXES, "Incorrect local interpolation support")
        return q

    verify_mixed_chambers(sections,{ANCHOR},actions=actions)


if __name__ == "__main__":
    verify()
