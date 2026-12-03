"""Exact imaginary-part exclusion at three paired-projection roots (standard library)."""

from functools import lru_cache
from math import prod

from HoldenTriples import BLOCKS
from IsoclinicGlobal import BASIS, PERMS, bracket_coordinates, exceptional_value, require
from IsoclinicGlobalClassical import hessian as reference_hessian, quadratic
from PairedProjectionObstructions import CASES, Polynomial
from SectionTree import read_sections


ZERO = Polynomial(())
ONE = Polynomial((1,))


def divide(p, q):
    """Rational polynomial quotient and remainder."""
    require(bool(q.coefficients), 'Polynomial division by zero')
    r = list(p.coefficients)
    d = len(q.coefficients) - 1
    out = [0] * max(0, len(r)-d)
    while len(r) > d:
        k = len(r) - d - 1
        t = r[-1] / q.coefficients[-1]
        out[k] = t
        for j, value in enumerate(q.coefficients):
            r[k+j] -= t*value
        while r and not r[-1]:
            r.pop()
    return Polynomial(out), Polynomial(r)


class Residue:
    """A rational polynomial evaluated modulo the specialized section polynomial."""

    def __init__(self, q, p):
        self.q = q
        self.p = divide(Polynomial.cast(p),q)[1]

    def cast(self, t):
        return t if isinstance(t, Residue) else Residue(self.q,t)

    def __bool__(self):
        return bool(self.p.coefficients)

    def __add__(self, other):
        return Residue(self.q, self.p+self.cast(other).p)

    __radd__ = __add__

    def __neg__(self):
        return Residue(self.q, -self.p)

    def __sub__(self, other):
        return self+(-self.cast(other))

    def __rsub__(self, other):
        return self.cast(other)+(-self)

    def __mul__(self, other):
        return Residue(self.q, self.p*self.cast(other).p)

    __rmul__ = __mul__

    def inverse(self):
        r, s = self.q, self.p
        a, b = ZERO, ONE
        while s.coefficients:
            quotient, remainder = divide(r,s)
            r, s, a, b = s, remainder, b, a-quotient*b
        require(len(r.coefficients)==1, 'An elimination pivot is not a unit')
        inverse = Residue(self.q, a*(1/r.coefficients[0]))
        require(not (self*inverse-1), 'The inverse must multiply to one modulo q')
        return inverse

    def __truediv__(self, other):
        return self*self.cast(other).inverse()


def dot(a, b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def apply(matrix, vector):
    return [dot(row,vector) for row in matrix]


@lru_cache(maxsize=1)
def hessian_coefficients():
    _, signs, linear, _ = bracket_coordinates()
    pencil = [reference_hessian(signs, linear, [int(i==j) for j in range(14)]) for i in range(14)]
    return [[tuple((k, pencil[k][i][j]) for k in range(14) if pencil[k][i][j])
             for j in range(14)] for i in range(14)]


def hessian(x):
    return [[sum(c*x[i] for i,c in entries) for entries in row] for row in hessian_coefficients()]


def two_kernel_vectors(M, zero, one):
    """Use the first twelve Hessian coordinates as pivots, and verify both vectors."""
    rows = [r[:12]+[-r[12],-r[13]] for r in M[:12]]
    for j in range(12):
        pivot = next((i for i in range(j,12) if rows[i][j]), None)
        require(pivot is not None, 'The first twelve Hessian columns should be independent')
        rows[j], rows[pivot] = rows[pivot], rows[j]
        inv = (rows[j][j]+zero).inverse()
        rows[j] = [inv*x for x in rows[j]]
        for i in range(12):
            if i != j and rows[i][j]:
                c = rows[i][j]
                rows[i] = [x-c*y for x,y in zip(rows[i],rows[j],strict=True)]
    u = [r[12] for r in rows] + [one,zero]
    v = [r[13] for r in rows] + [zero,one]
    require(not any(apply(M,u)+apply(M,v)), 'Both vectors must lie in the exact Hessian kernel')
    return u,v


def determinant(a, b):
    return a[0]*b[1] - a[1]*b[0]


def strict_positive(p, lo, hi):
    coefficients = p.interval_coefficients(lo,hi)
    return bool(coefficients) and min(coefficients)>=0 and max(coefficients)>0


def verify_case(row, axes, args, lo, hi, table):
    q = sum(coefficient * prod(Polynomial.cast(v)**k for v,k in zip(args,powers,strict=True))
            for powers,coefficient in table)
    require(0<lo<hi and q(lo)*q(hi)<0, 'The isolator has opposite signs')
    require(any(strict_positive(sign*q.derivative(),lo,hi) for sign in (-1,1)),
            'The root must be simple and unique in the isolator')
    x = [Residue(q,v) for v in args]
    zero, one = Residue(q,0), Residue(q,1)
    g = [zero+exceptional_value(PERMS[j],1)+sum(v for v,i in zip(x,axes,strict=True)
        if {PERMS[j][r] for r in BLOCKS[i][0]}==set(BLOCKS[i][1])) for j in BASIS]
    k = quadratic(hessian([one]*14),g)/2
    P = quadratic(hessian(g),g)/6
    require(strict_positive(k.p,lo,hi), 'The quadratic height denominator must be positive')
    h = [P-k*w for w in g]
    H = hessian(h)
    u,v = two_kernel_vectors(H,zero,one)
    Hu,Hv = hessian(u),hessian(v)
    W = apply(Hv,v)
    U = apply(Hu,u)
    V = [a+b for a,b in zip(apply(Hu,v),apply(Hv,u),strict=True)]
    target = apply(H,h)
    delta = determinant(U[:2],V[:2])
    inv = delta.inverse()
    A = -determinant(W[:2],V[:2])*inv
    B = -determinant(U[:2],W[:2])*inv
    a = determinant(target[:2],V[:2])*inv
    b = determinant(U[:2],target[:2])*inv
    require(not any(A*z+B*t+w for z,t,w in zip(U,V,W,strict=True)),
            'Check the homogeneous quadratic relations in all fourteen coordinates')
    require(not any(a*z+b*t-w for z,t,w in zip(U,V,target,strict=True)),
            'Check the inhomogeneous quadratic relations in all fourteen coordinates')
    require(strict_positive((B*B-A).p,lo,hi), 'The second square has strictly positive coefficient')
    require(strict_positive((2*B*b-a).p,lo,hi), 'The sum of squares has strictly negative value')
    print(f'Row {row}: degree {len(q.coefficients)-1}, rank 12, components 0 and 1, two-square exclusion.')


def verify():
    tables = read_sections()[6]
    for row, (axes,args,lo,hi) in CASES.items():
        require(tables[row][0]==axes, 'Unexpected coefficient ordering')
        verify_case(row,axes,args,lo,hi,tables[row][1])


if __name__ == '__main__':
    verify()
