"""Check the quadratic endpoint proof for section 2."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb, prod

from HoldenFiveCycles import add, monomials, multiply, scale
from HoldenPrincipalProjection import large_monomial, opposite_facets, simplex_monomial
from IsoclinicGlobal import require
from SectionTree import read_sections


def polys(words):
    return monomials('abcde', words)


def power(base, n):
    one = {(0,) * len(next(iter(base))): 1}
    for _ in range(n):
        one = multiply(one, base)
    return one


def coefficients():
    axes, rows = read_sections()[6][2]
    q = dict(rows)
    require(axes == (0, 1, 2, 3, 4, 9) and len(q) == 408 and max(p[5] for p in q) == 2,
            'Expected the original quadratic in the crossed coordinate')
    for (a,b,c,d,e,f),v in q.items():
        require(v == q.get((a,c,b,d,e,f)) == q.get((a,b,c,e,d,f)),
                'The principal and singleton exchanges must be independent')
    return q, tuple({p[:5]:v for p,v in q.items() if p[5] == k} for k in range(3))


def radial(coeff):
    t, v = polys('d e'), polys('de')
    bound = polys('1 b c bc')
    p = add(polys('1'),scale(polys('ab ac bc'),-1),scale(polys('abc'),2))
    c0 = multiply(bound,add(p,multiply(polys('a aa'),add(polys('1'),scale(polys('bc'),-1)))))
    c1 = multiply(multiply(polys('1 aa'),bound),t)
    c2 = add(multiply(add(scale(polys('aabc'),2),polys('aab aac'),scale(polys('abc'),-2),
                          scale(polys('a bc'),2),polys('b c')),v),scale(multiply(polys('a'),power(t,2)),-1))
    c3 = multiply(multiply(polys('1 aa'),t),v)
    c4 = multiply(add(polys('1 aa'),scale(polys('a'),-1)),power(v,2))
    require(coeff == add(c0,c1,c2,scale(c3,-1),scale(c4,-1)), 'Incorrect radial coefficient identity')
    require(all(sum(p[3:]) == k for k,row in enumerate((c0,c1,c2,c3,c4)) for p in row),
            'The final coefficient has the claimed radial powers')


def principal_charts():
    vertices = opposite_facets(3)
    return vertices[0],vertices[1],vertices[3],1,0


def chart_check(raw, charts, strict=False):
    degree = max(sum(w[:3]) for w in raw)
    for chart in charts:
        result = Counter()
        for w,coeff in raw.items():
            numerators = (large_monomial(w[:3],degree,chart) if isinstance(chart,int) else
                          simplex_monomial(w[:3],degree,chart))
            for h,v in numerators.items():
                result[h+w[3:]] += coeff*v
        require(all(v >= 0 for v in result.values()), f'Negative coefficient on chart {chart}')
        require(not strict or result[0,0,0,0,0] > 0, f'Missing strict anchor on chart {chart}')


def endpoint_chart(raw, high):
    dega = max(w[3] for w in raw)
    dege = max(w[4] for w in raw)
    result = Counter()

    @lru_cache(maxsize=None)
    def image(i,j):
        if high:
            # The two singleton coordinates are (1+h)(1+z)/J and z/(1+z).
            # J=a(1+z)+z. The removed denominator is J^dega (1+z)^dege.
            p = monomials('ahz', 'a az z')
            powers = {(0,m,j+n):comb(i,m)*comb(i+dege-j,n)
                      for m in range(i+1) for n in range(i+dege-j+1)}
            return multiply(power(p,dega-i),powers)
        # The singleton coordinates are 1+h+z and 1+z in this chart.
        return multiply(power(monomials('ahz','1 h z'),i),power(monomials('ahz','1 z'),j))

    for (a,b,c,d,e),value in raw.items():
        for (i,j,k),coef in image(d,e).items():
            result[a+i,b,c,j,k] += value*coef
    return {powers:coeff for powers,coeff in result.items() if coeff}


def witness(q):
    Q = Fraction
    a,b,c = Q(1,40),Q(1,16),Q(1,16)
    u = 1-a*(b+c)
    D,E = Q(40),Q(1,64)

    def value(F):
        args = (a,b,c,u*D,u*E,u*F)
        return sum(coeff*prod(x**k for x,k in zip(args,powers,strict=True)) for powers,coeff in q.items())

    require(all(x*(y+z)<1 for x,y,z in ((a,b,c),(b,a,c),(c,a,b))) and a+b+c<2,
            'The witness must remain in the small principal region')
    for F in (Q(100),Q(128)):
        left = (1+D)*(1+E+a)+F*(1-D*(E+a))
        right = (1+E)*(1+D+a)+F*(1-E*(D+a))
        require(left < 0 < (left+right)/2 and D+E+F-a*(D+E)*F > 0,
                'The witness must pass the averaged cost and fail the directional cost')
    require(value(Q(100)) > 0 > value(Q(128)), 'No sign crossing for the averaged cost witness')


def verify():
    q, (q0,q1,q2) = coefficients()
    radial(q2)
    charts = principal_charts()
    chart_check(q0, charts, strict=True)
    vertex = add(multiply(add(polys('1 aa'),scale(polys('a'),-1)),q1),
                 scale(multiply(polys('d e de'),q2),-1),
                 scale(multiply(multiply(add(polys('aa'),scale(polys('aaa'),-1)),polys('de')),
                                add(polys('dd ee'),scale(polys('de'),-2))),-2))
    chart_check(vertex, charts[:4])
    chart_check(add(q1,scale(multiply(polys('d e de'),q2),-1)), charts[4:])
    h = add(polys('ad de'),scale(polys('1'),-1))
    head = multiply(polys('1 d'),polys('1 e a'))
    endpoint = add(multiply(power(h,2),q0),multiply(multiply(h,head),q1),multiply(power(head,2),q2))
    for high in (False,True):
        chart_check(endpoint_chart(endpoint,high), charts)
    witness(q)
    print('Verified section 2 radial identity, 20 chart signs, and the averaged cost witness.')


if __name__ == '__main__':
    verify()
