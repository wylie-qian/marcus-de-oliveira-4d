"""Check matching-polynomial sections on the projected principal cost region."""

from collections import Counter
from functools import lru_cache

from HoldenFourAxes import multinomial_terms
from HoldenFiveCycles import add, divide_exact, evaluate, monomials, scale
from HoldenSubface import multiply, primitive
from IsoclinicGlobal import CONTACTS, require
from IsoclinicGlobalClassical import DEGREE, lattice


THREE_PRINCIPAL_TWO_CROSSED = (0, 1, 2, 7, 8)
TWO_PRINCIPAL_DISJOINT = (0, 1, 3, 6, 7, 9)
PROJECTED_CASES = (
    (0, 1, 7, 9, 12),
    (0, 1, 2, 3, 4, 5),
    (0, 1, 2, 3, 8, 10),
    (0, 1, 2, 7, 9, 11),
    (0, 1, 3, 8, 10, 12),
    (0, 1, 7, 8, 9, 11),
)


def crossed_factor(x, y, c, d, e):
    return ((1+c)*(1-y-c*x+2*y*c) +
            (d+e)*(1+c+c*c-y*(c*c-c+1)-c*x) +
            d*e*(1-c)*(1+2*c-y-c*x))


def verify_crossed_factor(section, actions):
    axes = THREE_PRINCIPAL_TWO_CROSSED
    require(tuple(CONTACTS[i] for i in axes) == ("2143","3412","4321","3142","2413"),
            "Unexpected block labels for the mixed factor")
    require(any(g[0] == 2 and {g[9],g[10]} == {7,8} for g in actions),
            "The DFF cost bound must hold for the last three coordinates")
    poly = section(axes)
    zero = poly[(0,)*len(axes)]
    require(zero > 0 and max(map(sum,poly)) <= DEGREE == 9, "Incorrect spectral degree")
    count = 0
    for point in lattice(5, DEGREE):
        a, b, c, d, e = point
        x, y = a+b, a*b
        expected = (1+a)*(1+b)*(1+d)*(1+e)*crossed_factor(x,y,c,d,e)
        require(evaluate(poly,point) == zero*expected, "Incorrect mixed factor of Q")
        count += 1
    require(count == 2002, "Unexpected interpolation grid")


@lru_cache(maxsize=None)
def linear_power(n, indices, degree, constant):
    """Expand a sum of selected variables, with optional constant one."""
    result = {}
    for exponents, value in multinomial_terms(degree, len(indices)):
        if constant or sum(exponents) == degree:
            powers = [0]*n
            for index, exponent in zip(indices, exponents):
                powers[index] = exponent
            result[tuple(powers)] = value
    return result


def opposite_facets(n):
    unit = tuple(tuple(int(i == j) for i in range(n)) for j in range(n))
    if n == 2:
        return [(v,(1,1)) for v in unit]
    require(n == 3, "Expected two or three principal axes")
    double = tuple(tuple(1-x for x in v) for v in unit)
    return [(unit[i],) + tuple(double[j] for j in range(n) if j != i)
            for i in range(n)] + [double]


@lru_cache(maxsize=None)
def simplex_monomial(powers, degree, vertices):
    n = len(powers)
    result = linear_power(n, tuple(range(n)), degree-sum(powers), True)
    for j, power in enumerate(powers):
        if power:
            indices = tuple(i for i in range(n) if vertices[i][j])
            result = multiply(result,linear_power(n,indices,power,False))
    return result


@lru_cache(maxsize=None)
def large_monomial(powers, degree, star):
    n = len(powers)
    others = tuple(i for i in range(n) if i != star)
    used = sum(powers[i] for i in others)
    result = multiply(linear_power(n,(star,),degree+powers[star]-used,True),
                      linear_power(n,others,degree-used,True))
    return {tuple(x+(powers[i] if i != star else 0) for i,x in enumerate(q)):v
            for q,v in result.items()}


def verify_projected_section(poly, n):
    degree = max(sum(p[:n]) for p in poly)
    zero = (0,)*len(next(iter(poly)))
    for cell in opposite_facets(n) + list(range(n)):
        coefficients = Counter()
        for powers, value in poly.items():
            if isinstance(cell,int):
                image = large_monomial(powers[:n],degree,cell)
            else:
                image = simplex_monomial(powers[:n],degree,cell)
            for indices, coefficient in image.items():
                coefficients[indices+powers[n:]] += coefficient*value
        require(min(coefficients.values()) >= 0 and coefficients[zero] > 0,
                "Expected positive constant and nonnegative coefficients in every chamber")


def verify_compressed_case(section, actions, known, canonical):
    axes = TWO_PRINCIPAL_DISJOINT
    require(any((g[9],{g[3],g[4]}) == (7,{3,6}) for g in actions),
            "The two singletons must satisfy the CCF bound with crossed block 7")
    positive = monomials("abcdef","1 f e ef d df c cd")
    mixed = divide_exact(section(axes),positive)
    # b=t/[a(1+t)], with the other four coordinates divided by 1+t.
    degree = max(sum(p[1:]) for p in mixed)
    b_degree = max(p[1] for p in mixed)
    rows = [Counter() for _ in range(degree+1)]
    for (a,b,*rest),value in mixed.items():
        out = (a+b_degree-b,*rest)
        for (j,),coefficient in multinomial_terms(degree-b-sum(rest),1):
            rows[b+j][out] += value*coefficient
    require(len(rows) >= 5 and all(not any(row.values()) for row in rows[5:]),
            "Incorrect degree in the projected parameter")
    rows = rows[:5]
    proper = {p[:1]+p[2:]:v for p,v in mixed.items() if p[1] == 0}
    kept = axes[:1]+axes[2:]
    require(canonical(kept) in known, "The retained five-axis slice needs a positive certificate")
    local_positive = monomials("acdef","1 f e ef d df c cd")
    require(primitive(multiply(proper,local_positive)) == primitive(section(kept)),
            "The constant row requires the five-axis positive slice")
    for p,v in proper.items():
        require(rows[0][(p[0]+b_degree,*p[1:])] == v, "Incorrect constant row")
    require(len(rows[0]) == len(proper), "Unexpected monomial in the constant row")

    def terms(words):
        return monomials("acdef",words)

    ccf = add(terms("1 c d cd e"),scale(terms("cde"),-1))
    dcf = add(terms("c f"),scale(terms("acf"),-1))
    square = add(terms("aa cc"),scale(terms("ac"),-2))
    first = add(multiply(terms("ad ac"),ccf),multiply(terms("aef"),square),
                multiply(add(terms("ade acd"),scale(terms("ac"),2)),dcf))
    second = multiply(terms("ae ac"),dcf)
    for index, row in enumerate(rows[1:],1):
        row = {p:v for p,v in row.items() if v}
        common = tuple(min(p[i] for p in row) for i in range(5))
        normalized = primitive({tuple(i-j for i,j in zip(p,common)):v for p,v in row.items()})
        lower = {1:first,2:second}.get(index,{})
        residual = add(normalized,scale(lower,-1))
        require(all(v >= 0 for v in residual.values()), "Incorrect compressed coefficient bound")
    return axes


def verify_principal_cases(section, actions):
    verify_crossed_factor(section, actions)
    for axes in PROJECTED_CASES:
        n = sum(i < 3 for i in axes)
        verify_projected_section(section(axes), n)
    print("Verified the three-principal mixed factor on 2,002 exact points "
          "and all principal chambers of six further supports.")
    return {THREE_PRINCIPAL_TWO_CROSSED, *PROJECTED_CASES}
