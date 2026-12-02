"""Check principal-cost chambers after reserving a singleton and a crossed pair."""

from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb

from HoldenFiveCycles import add, divide_exact, monomials, multiply, scale
from HoldenFourAxes import multinomial_terms
from HoldenPrincipalProjection import large_monomial, opposite_facets, simplex_monomial
from IsoclinicGlobal import require


CASES = ((0,1,2,3,4,7),(0,1,2,3,7,10))
TWO_PRINCIPAL_THREE_CROSSED = (0,1,3,7,9,12)


@lru_cache(maxsize=None)
def expand_slack(n, pivot, power):
    others = tuple(i for i in range(n) if i != pivot)
    result = {}
    for p,v in multinomial_terms(power,len(others)):
        q = [0]*n
        for j,k in zip(others,p):
            q[j] = k
        q[pivot] = sum(p)
        result[tuple(q)] = (-1)**sum(p)*v
    return result


def harmonic_substitution(poly, n, pivot, singleton, crossed):
    # h=u*t/[a(1+t)], x_singleton=h*(1+r), x_crossed=h*(1+r)/r.
    degree = max(p[singleton]+p[crossed] for p in poly)
    crossed_degree = max(p[crossed] for p in poly)
    coefficients = Counter()
    for p,value in poly.items():
        used = p[singleton]+p[crossed]
        for slack,v in expand_slack(n,pivot,used).items():
            q = list(p)
            q[:n] = [x+y for x,y in zip(p,slack)]
            q[pivot] += degree-used
            for i in range(used+1):
                q[crossed] = crossed_degree-p[crossed]+i
                factor = value*v*comb(used,i)
                for j in range(degree-used+1):
                    q[singleton] = used+j
                    coefficients[tuple(q)] += factor*comb(degree-used,j)
    return {p:v for p,v in coefficients.items() if v}


def verify_principal_chart(poly, n, cell):
    degree = max(sum(p[:n]) for p in poly)
    result = Counter()
    for p,v in poly.items():
        if isinstance(cell,int):
            row = large_monomial(p[:n],degree,cell)
        else:
            row = simplex_monomial(p[:n],degree,cell)
        for i,t in row.items():
            result[i+p[n:]] += v*t
    require(min(result.values()) >= 0, "A principal chart has a negative coefficient")
    principal_monomials = {tuple(i for i in range(n) if p[i]) for p,v in result.items() if v>0}
    # The harmonic parameters and remaining ordinary coefficients are positive.
    # A principal chart can have zero coordinates, including a large pivot equal to one.
    if isinstance(cell,int):
        supports = [set(range(n))-{cell}]
    else:
        supports = [set(face) for size in range(1,n+1) for face in combinations(range(n),size)
                    if all(any(cell[i][j] for i in face) for j in range(n))]
    for support in supports:
        require(any(set(p) <= support for p in principal_monomials),
                "Strict positivity must also hold on the chamber boundaries")


def verify_harmonic_cases(sections, actions):
    require(any((g[0],g[3],g[9]) == (2,3,7) for g in actions),
            "The harmonic projection needs its unitary DCF inequality")
    n = 3
    for axes in CASES:
        projected = harmonic_substitution(sections(axes),n,2,axes.index(3),axes.index(7))
        for cell in opposite_facets(n)+list(range(n)):
            verify_principal_chart(projected,n,cell)
    axes = TWO_PRINCIPAL_THREE_CROSSED
    terms = lambda words: monomials("abcdef",words)
    mixed = divide_exact(sections(axes),terms("1 c d e f cf de df ef"))
    require(all(p[3] <= 1 and p[5] <= 1 for p in mixed), "Expected two affine crossed variables")
    both = {p:v for p,v in mixed.items() if p[3] == p[5] == 1}
    difference = add(terms("a"),scale(terms("b c"),-1))
    positive = add(terms("1 abb abc ac bb bc b c"),
                   multiply(terms("a"),add(terms("1"),scale(terms("ab"),-1))),
                   multiply(terms("e"),multiply(difference,difference)))
    require(both == multiply(terms("df"),positive), "Incorrect jointly affine coefficient")
    rest = {p:v for p,v in mixed.items() if p not in both}
    projected = harmonic_substitution(rest,2,0,2,4)
    for cell in opposite_facets(2)+list(range(2)):
        verify_principal_chart(projected,2,cell)
    print("Verified the harmonic singleton-pair projection on every principal chamber of three slices.")
    return {*CASES,axes}
