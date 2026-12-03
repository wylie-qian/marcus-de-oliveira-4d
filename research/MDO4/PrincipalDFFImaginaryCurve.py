"""Exclude the full row-4 curve with a=1/6, b=1/4, d=128, e=8, and f>0."""
from fractions import Fraction as Q
from math import prod

from HoldenTriples import BLOCKS
from IsoclinicGlobal import BASIS, PERMS, dot, exceptional_value, require
from PairedImaginaryWitnesses import apply, divide, hessian
from PairedProjectionObstructions import Polynomial
from SectionTree import read_sections
from SpectralRowObstruction import interpolate


X = Polynomial((0, 1))
N = Polynomial((-2033151925, 8487583331, -109999888))
D = Polynomial((2033151925, -8487583331, 502666429))
L = Polynomial((-14840525, 60978238))
S = Polynomial((26441, -23383, 1457))
PIVOT = Polynomial((1526621806927787075935625, -6298622761417889684261925,
                    74046536291310925541058))
LO, HI = Q(6, 25), Q(4861, 20000)
AXES = (0, 1, 2, 3, 7, 8)


def equal(p, q):
    return not (p-q).coefficients


def positive(p, lo=LO, hi=HI):
    coefficients = p.interval_coefficients(lo, hi)
    return bool(coefficients) and min(coefficients)>0


def exact_integer(x):
    require(x.denominator == 1, "Expected an integer evaluation")
    return int(x)


def check_root_equation():
    axes, table = read_sections()[6][4]
    require(axes == AXES, "Unexpected row or coordinate order")
    # Coefficients in f of the stored section, after fixing a,b,d,e.
    coef = [Polynomial(()) for _ in range(3)]
    for (a,b,c,d,e,f), weight in table:
        coef[f] += weight*Q(1,6)**a*Q(1,4)**b*128**d*8**e*X**c
    scalar = coef[0](0) / (-N(0))
    require(scalar>0 and all(equal(r, scalar*z) for r,z in zip(coef, (-N,D-N,D))),
            "The section must be a positive multiple of (1+f)(fD-N)")
    require(equal(N+D, 392666541*X**2), "Positive common numerator")
    require(N(LO)<0 and D(HI)<0 and positive(N.derivative(),Q(0),Q(1))
            and positive(-D.derivative(),Q(0),Q(1)), "The root must lie in the stated interval")
    # At each f>0, the quadratic in c is strictly decreasing on [0,1]
    # and has opposite endpoint signs. This proves the whole positive parameter is represented.
    require(D(0)>0 and N(0)<0 and D(1)<0 and N(1)>0, "Root endpoints in c")


def real_height():
    # g is 12D times the ordinary gap. Multiplying a matching score by
    # a nonzero real scalar preserves the imaginary equations.
    vals = (2*D, 3*D, 12*X*D, 1536*D, 96*D, 12*N)
    g = [12*D*exceptional_value(PERMS[j],1) + sum(val for val,axis in zip(vals,AXES)
         if {PERMS[j][i] for i in BLOCKS[axis][0]} == set(BLOCKS[axis][1])) for j in BASIS]
    J = hessian([1]*14)
    k = dot(g,apply(J,g))
    cubic = dot(g,apply(hessian(g),g))
    require(equal(k,-12*L*S*D) and positive(-L) and positive(S), "Positive quadratic height")
    scale = 36*S*D
    score = []
    for v in g:
        h,r = divide(cubic-3*k*v, scale)
        require(not r.coefficients and len(h.coefficients)<=5, "Exact quartic real score")
        score.append(h)
    require(equal(dot(score,apply(J,score))*scale**2,9*k**3), "The score has positive J-value")
    return J,score


def cramer_kernel(matrix):
    """Fraction-free elimination with two right-hand sides, returning polynomial Cramer columns."""
    n = len(matrix)-2
    rows = [row[:n]+[-row[n],-row[n+1]] for row in matrix[:n]]
    last, sign = 1, 1
    for i in range(n-1):
        j = next(j for j in range(i,n) if rows[j][i])
        if i != j:
            rows[i],rows[j] = rows[j],rows[i]
            sign = -sign
        pivot = rows[i][i]
        for row in rows[i+1:]:
            v = row[i]
            for k in range(i+1,n+2):
                numerator = pivot*row[k]-v*rows[i][k]
                value,remainder = divmod(numerator,last)
                require(remainder == 0, "Nonexact elimination")
                row[k] = value
            row[i] = 0
        last = pivot
    det = sign*rows[-1][n-1]
    require(det != 0, "Choose nonsingular interpolation nodes")
    columns = []
    for side in (0,1):
        v = [0]*n
        for i in reversed(range(n)):
            z = det*rows[i][n+side] - sum(rows[i][j]*v[j] for j in range(i+1,n))
            v[i],r = divmod(z,rows[i][i])
            require(r == 0, "Nonintegral Cramer column")
        columns.append(v+([det,0] if side == 0 else [0,det]))
    return det,*columns


def common_factors(t):
    l,d,p = (exact_integer(poly(t)) for poly in (L,D,PIVOT))
    return (t**6*l**8*p**2*d**10, t**12*l**18*p**2*d**19, t**22*l**37*p**6*d**39)


def polynomial_from_one(values):
    result = Polynomial(())
    for value in reversed(interpolate(values)):
        result = result*(X-1)+value
    return result


def verify():
    check_root_equation()
    J,score = real_height()
    samples = []
    # The leading determinant and each Cramer coordinate have degree <=12*4.
    # Kernel equations have degree <=52, and the Gram determinant degree <=4*48.
    for t in range(1,194):
        h = [exact_integer(p(t)) for p in score]
        H = hessian(h)
        delta,u,v = cramer_kernel(H)
        require(not any(apply(H,u)+apply(H,v)), "Invalid polynomial kernel columns")
        j_u,j_v = apply(J,u),apply(J,v)
        a,b,k = dot(u,j_u),dot(u,j_v),dot(v,j_v)
        samples.append(((delta,a,a*k-b*b),common_factors(t)))
    residuals = []
    for i,degree in enumerate((0,5,4)):
        r = polynomial_from_one([Q(vals[i],factors[i]) for vals,factors in samples[:degree+1]])
        for t,(vals,factors) in enumerate(samples,1):
            require(vals[i] == r(t)*factors[i], "Invalid determinant or Gram factorization")
        residuals.append(r)
    # D>0 on the root. All other factors have constant sign on [LO,HI].
    require(positive(PIVOT) and positive(residuals[0]) and positive(-residuals[1])
            and positive(-residuals[2]), "The principal pivot and Gram signs must be strict")
    print("Row 4: every f>0 has one root 0<c<1. The Hessian kernel has dimension two.")
    print("All 193 exact evaluations certify positive score and negative definite kernel for H(1).")


if __name__ == "__main__":
    verify()
