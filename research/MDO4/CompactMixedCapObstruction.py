"""Exact root of section 22 with all 210 paired discriminants positive."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import lcm, prod

from HoldenTriples import BLOCKS
from IsoclinicGlobal import BASIS, PERMS, bracket_coordinates, exceptional_value, require
from MixedCapData import AXES, load_inputs, slice_at


POINTS = tuple(range(8))
QUARTETS = tuple(q for q in combinations(POINTS,4) if 0 in q)
INDEX = {q:i for i,q in enumerate(QUARTETS)}


def partitions(q):
    a,b,c,d = q
    return (((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c)))


def complement(q):
    return tuple(x for x in POINTS if x not in q)


def coordinate_matching(x):
    return tuple(exceptional_value(PERMS[i],1) + sum(v for r,v in zip(AXES,x)
                 if {PERMS[i][a] for a in BLOCKS[r][0]} == set(BLOCKS[r][1])) for i in BASIS)


def signs_of_discriminants(gap):
    matchings, signs, linear, _ = bracket_coordinates()
    matching_index = {edges:j for j,edges in enumerate(matchings)}
    ones = tuple(map(sum,linear))
    g = tuple(sum(a*b for a,b in zip(gap,row)) for row in linear)
    k = Fraction(1,2)*sum(s*u*a**2 for s,u,a in zip(signs,ones,g))
    h = Fraction(1,6)*sum(s*a**3 for s,a in zip(signs,g))
    require(k.sign()!=0,'The height must be finite')
    z = tuple(h*u-k*a for u,a in zip(ones,g))
    rectangles = []
    for q in QUARTETS:
        i,j,l,t = (matching_index[tuple(sorted(p+r))] for p in partitions(q)[:2]
                   for r in partitions(complement(q))[:2])
        rectangles.append(z[j]*z[l]-z[i]*z[t])

    def rectangle(q):
        return rectangles[INDEX[tuple(sorted(q)) if 0 in q else complement(q)]]

    for s,t in combinations(combinations(POINTS,2),2):
        if set(s)&set(t):
            continue
        # Changing the orientation of the four blocks multiplies all three
        # complementary products by the same sign, which squares out.
        a,b,c = (rectangle(s+p)*rectangle(s+q) for p,q in partitions(complement(s+t)))
        yield ((a-b-c)**2-4*b*c).sign()


@dataclass(frozen=True)
class Number:
    real: Fraction
    radical: Fraction = Fraction(0)

    def __add__(self, other):
        if not isinstance(other, Number):
            other = Number(other)
        return Number(self.real + other.real, self.radical + other.radical)

    __radd__ = __add__

    def __neg__(self):
        return Number(-self.real, -self.radical)

    def __sub__(self, other):
        return self + -other

    def __mul__(self, other):
        if not isinstance(other, Number):
            other = Number(other)
        return Number(self.real * other.real + DISCRIMINANT * self.radical * other.radical,
                      self.real * other.radical + self.radical * other.real)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        return prod([self] * exponent, start=Number(Fraction(1)))

    def sign(self):
        a,b = self.real,self.radical
        if a >= 0 and b >= 0: return int(a > 0 or b > 0)
        if a <= 0 and b <= 0: return -int(a < 0 or b < 0)
        c = a*a - DISCRIMINANT * b*b
        return ((c > 0) - (c < 0)) * (1 if a > 0 else -1)


X = tuple(map(Fraction, ('1/10','1/14','1/5','5','65')))
TABLE = load_inputs()[0][6][22][1]
Q0,Q1,Q2 = (sum(c*prod(x**e for x,e in zip(X,p)) for p,c in slice_at(TABLE,k).items()) for k in range(3))
DISCRIMINANT = Q1*Q1 - 4*Q0*Q2


def verify():
    require(DISCRIMINANT > 0,'Real quadratic root required')
    f = Number(-Q1/(2*Q2),1/(2*Q2))
    require(f.sign() > 0 and (Q0 + f*Q1 + f**2*Q2).sign() == 0, 'Invalid positive root')
    signs = list(signs_of_discriminants(coordinate_matching((*X,f))))
    require(len(signs)==210 and min(signs)==1,'A paired discriminant failed')
    a,b,c,d,e = X
    u = 1-a*b
    C,D,E,F = c/u,d/u,e/u,f*(1/u)
    cap_a = C+D+E-a*(C+D)*E
    cap_b = F + C - F*(b*C)
    ccf_a = (1+C)*(1+D+a)+E*(1-C*(D+a))
    ccf_b = (1+D)*(1+C+a)+E*(1-D*(C+a))
    require(u>0 and cap_a>0 and cap_b.sign()>0 and ccf_a>0 and ccf_b<0,'Unexpected physical cost signs')
    denominator = lcm(*(a.denominator for a in (Q0,Q1,Q2)))
    print('Positive root of',tuple(int(denominator*a) for a in (Q0,Q1,Q2)),
          'at', X, 'and all',len(signs),'paired discriminants strictly positive.')


if __name__=='__main__':
    verify()
