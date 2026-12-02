"""Verify the two principal constraints that use the same singleton mass."""

from itertools import product
import json
from pathlib import Path

from IsoclinicGlobal import require


AXES = (0,1,2,3,7,9)
N = 6
BASE = 256
ONE = {0:1}


def add(left,right):
    result = dict(left)
    for p,v in right.items():
        result[p] = result.get(p,0)+v
    return {p:v for p,v in result.items() if v}


def mul(left,right):
    if not left or not right:
        return {}
    if len(left)>len(right):
        left,right = right,left
    result = {}
    for p,v in left.items():
        for q,w in right.items():
            index = p+q
            result[index] = result.get(index,0)+v*w
    return {p:v for p,v in result.items() if v}


def exponents(code,base):
    return tuple(code//base**i % base for i in range(N))


def encode(powers):
    return sum(k*BASE**i for i,k in enumerate(powers))


def checked_mul(left,right):
    if left and right:
        for i in range(N):
            high_left = max((k>>(8*i)) & 255 for k in left)
            high_right = max((k>>(8*i)) & 255 for k in right)
            require(high_left+high_right < BASE, "Coordinate identity exceeds its exponent radix")
    return mul(left,right)


class Ratio:
    """Unreduced rational functions for cross-checking the supplied chart maps."""
    def __init__(self, numerator, denominator=None):
        if isinstance(numerator,Ratio):
            self.n, self.d = numerator.n, numerator.d
        else:
            self.n = {0:numerator} if isinstance(numerator,int) else numerator
            self.d = ONE if denominator is None else denominator

    def __add__(self, other):
        other = Ratio(other)
        return Ratio(add(checked_mul(self.n,other.d),checked_mul(self.d,other.n)),
                     checked_mul(self.d,other.d))

    __radd__ = __add__

    def __neg__(self):
        return Ratio({p:-v for p,v in self.n.items()},self.d)

    def __sub__(self, other):
        return self+(-Ratio(other))

    def __rsub__(self, other):
        return Ratio(other)+(-self)

    def __mul__(self, other):
        other = Ratio(other)
        return Ratio(checked_mul(self.n,other.n),checked_mul(self.d,other.d))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = Ratio(other)
        return Ratio(checked_mul(self.n,other.d),checked_mul(self.d,other.n))

    def __rtruediv__(self, other):
        return Ratio(other)/self


def expected_map(order,region,branch):
    x,y,z,r,s,t = (Ratio({BASE**i:1}) for i in range(N))
    if region == "large":
        high = 1+x
        ordered = (high,(y+z)/(high*(1+y+2*z)),z/(high*(1+y+2*z)))
    elif region == "small1":
        den = 1+x+y+z
        ordered = ((x+y+z)/den,(y+z/2)/den,(z/2)/den)
    else:
        den = 1+x+y+z
        ordered = ((x+y+2*z/3)/den,(x+y/2+2*z/3)/den,(y/2+2*z/3)/den)
    a,b,c = (ordered[order.index(i)] for i in range(3))
    k, l = a/(1-a*(b+c)), c/(1-c*(a+b))
    if branch == "low":
        inverse = k+r
        first, second = s,t
    elif branch == "mid":
        inverse = (l+k*r)/(1+r)
        first, second = (1+r)*s/((k-l)*(1+s)),t
    else:
        inverse = l/(1+r)
        first = (1+r)*s/((k-l+k*r)*(1+s))
        second = (1+r)*t/(l*r*(1+t))
    return (a,b,c,1/inverse,second,first)


def polynomial_map(data):
    result = []
    for terms in data:
        poly = {}
        for index,value in terms:
            require(type(index) is int and 0 <= index < 10**N and
                    type(value) is int and value>0, "Invalid positive chart monomial")
            power = encode(exponents(index,10))
            require(power not in poly, "Duplicate chart monomial")
            poly[power] = value
        require(poly, "A chart numerator or denominator is missing")
        result.append(poly)
    return result


def expand(source, coords, order):
    degrees = [max(p[i] for p in source) for i in range(N)]
    # Exponent addition is encoded by integer addition. Bound every digit
    # before performing products so distinct exponent vectors cannot collide.
    chart_degrees = [[max(max(exponents(k,BASE)[j] for k in n),
                          max(exponents(k,BASE)[j] for k in d))
                      for j in range(N)] for n,d in coords]
    require(all(sum(degrees[i]*chart_degrees[i][j] for i in range(N)) < BASE for j in range(N)),
            "Packed monomial exponents must not carry")
    terms = {}
    for p,v in source.items():
        prefix = tuple(p[i] for i in order)
        terms[prefix] = {0:v}
    for i in reversed(order):
        numerator, denominator = coords[i]
        powers = [ONE]
        for j in range(degrees[i]):
            powers.append(mul(powers[-1],denominator))
        groups = {}
        for p,row in terms.items():
            groups.setdefault(p[:-1],{})[p[-1]] = row
        terms = {}
        for prefix,entries in groups.items():
            result = {}
            for j in range(degrees[i],-1,-1):
                result = mul(result,numerator)
                if j in entries:
                    result = add(result,mul(entries[j],powers[degrees[i]-j]))
            terms[prefix] = result
    return terms[()]


def surviving_monomials(poly, coords):
    def active_variables(p):
        return sum(1<<i for i in range(N) if (p>>(8*i)) & 255)
    # Small charts and equality of two principal coefficients permit zeros.
    # All six original coefficients must be positive with finite denominators.
    if 0 in poly:
        return
    masks = {active_variables(p) for p in poly}
    for support in range(1<<N):
        if all(any(active_variables(p) & ~support == 0 for p in factor)
               for pair in coords for factor in pair):
            require(any(mask & ~support == 0 for mask in masks),
                    "No strictly positive coefficient on an allowed face")


def verify_shared_singleton(sections, actions):
    require(any(tuple(g[i] for i in AXES) == (2,1,0,3,9,7) for g in actions),
            "Exchanging the two constrained principal axes must preserve the slice")
    require(any(tuple(g[i] for i in (0,3,9)) == (2,3,7) for g in actions),
            "Both principal axes must satisfy DCF with this singleton")
    data = json.loads(Path(__file__).with_name("shared-singleton-maps.json").read_text())
    maps = polynomial_map(data["polynomials"])
    orders = ((0,1,2),(0,2,1),(1,0,2))
    remaining = set(product(orders,("small1","small2","large"),("low","mid","high")))
    for order,region,branch,indices in data["charts"]:
        key = (tuple(order),region,branch)
        require(key in remaining and len(indices)==N, "Unexpected shared-singleton chamber")
        remaining.remove(key)
        coords = [(maps[i],maps[j]) for i,j in indices]
        for expected,(num,den) in zip(expected_map(*key),coords):
            require(checked_mul(expected.n,den) == checked_mul(expected.d,num), "Incorrect reduced chamber map")
        result = expand(sections(AXES),coords,(0,1,2,3,4,5))
        require(all(v>0 for v in result.values()), "Negative transformed spectral coefficient")
        surviving_monomials(result,coords)
    require(not remaining, "Missing shared-singleton chamber")
    print("Verified the two shared-singleton bounds on all 27 ordered principal chambers.")
    return AXES
