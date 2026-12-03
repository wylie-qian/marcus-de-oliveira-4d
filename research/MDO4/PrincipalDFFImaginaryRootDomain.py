"""Exact exclusion on the entire positive row-4 root domain at a=1/6, b=1/4."""

from collections import defaultdict
from itertools import combinations
from math import prod

from flint import fmpz_mat, fmpz_mpoly_ctx
from EliminantSections import determinant, exact_quotient
from HoldenTriples import BLOCKS
from IsoclinicGlobal import BASIS, PERMS, dot, exceptional_value, require
from PairedImaginaryWitnesses import apply, hessian
from PrincipalDFFImaginaryRegion import (
    AXES, RING, C, D, E, F, ZERO, ONE, ORDER,
    common_factor, lift_columns, normalized_height, root_equation,
)


def homogenize(polynomial, coordinates):
    """Substitute the given numerator and denominator for each variable."""
    powers = [[p**j*q**(n-j) for j in range(n+1)]
              for (p,q),n in zip(coordinates,map(int,polynomial.degrees()),strict=True)]
    return sum((v*prod(xs[int(j)] for xs,j in zip(powers,k,strict=True))
                for k,v in polynomial.to_dict().items()),ZERO)


def positive_coefficients(polynomial):
    return bool(polynomial) and all(v>0 for v in polynomial.to_dict().values())


def parameter_polynomials():
    a = 576*D**2-1680*D-2135
    b = 35*(24*D+23)
    c0 = 1656*D**2+3815*D+2135
    br = 1632*D**2+2660*D+1050
    cr = 1156*D**2+2240*D+1085
    require((D+1)*(c0-br)-cr == D**2*(24*D+23), "Lower bound for the scaled parameter")
    require(positive_coefficients(c0-br), "Strict separation of the parameter boundaries")
    return a,b,c0,br,cr


def check_root_domain(n, den):
    a,b,c0,br,cr = parameter_polynomials()
    t = a*E-c0
    znum = (D+E+1)*(1-C)
    require(den == b*znum*(znum+D*C)-t*C*(znum+(D+1)*C),
            "Incorrect reciprocal coordinate identity")
    require(n+den == C**2*(a*E**2-br*E+cr), "Incorrect sum of numerator and denominator")


def check_section_square(n, den):
    """Verify the determinant polynomial and its cubic-height specialization."""
    ring = fmpz_mpoly_ctx.get(("c","d","e","f","m"),"lex")
    c,d,e,f,m = ring.gens()
    zero = ring.constant(0)
    gap = [12*exceptional_value(PERMS[j],1) + sum((v for axis,v in
           zip(AXES,(2,3,12*c,12*d,12*e,12*f),strict=True)
           if {PERMS[j][i] for i in BLOCKS[axis][0]} == set(BLOCKS[axis][1])),zero)
           for j in BASIS]
    jmat, hmat = hessian([1]*14), hessian(gap)
    pencil = [[m*jmat[i][j]-hmat[i][j]+zero for j in range(14)] for i in range(14)]
    det = determinant(pencil,ring)
    coefficients = [dict() for _ in range(4)]
    for (*powers,index),value in det.to_dict().items():
        require(index<=3, "The height determinant must be cubic")
        coefficients[int(index)][tuple(map(int,powers))]=value
    d0,d1,d2,d3 = (RING.from_dict(p) for p in coefficients)
    # The following invariants are for the gap multiplied by 12.
    k = exact_quotient(dot(gap,apply(jmat,gap)),2)
    p = exact_quotient(dot(gap,apply(hmat,gap)),6)

    def remove_height(poly):
        require(poly.degrees()[4] == 0, "Unexpected height dependence")
        return RING.from_dict({tuple(map(int,k[:-1])):v for k,v in poly.to_dict().items()})

    k,p = remove_height(k),remove_height(p)
    require(k == 144*(1-C)*(E+F)+60*C+150, "Incorrect quadratic height invariant")
    q = (1+F)*(F*den-n)
    require(k**2*d0+k*p*d1+p**2*d2+p**3*exact_quotient(d3,k)
            == -(12**14//4)*q**2, "Incorrect height determinant square")


def normalized_kernel_gram(n, den):
    h,shift,k,scale = normalized_height(n,den)
    require(k == den*(288*(1-C)*(E*den+n)+(120*C+300)*den), "Incorrect scaled quadratic")
    scale_factor = exact_quotient(scale,36*den)
    require(positive_coefficients(homogenize(scale_factor,((C,1+C),(D,ONE),(E,ONE),(F,ONE)))),
            "The common height factor must stay positive")
    integer_shift = hessian([1]*14)
    require(shift == [[integer_shift[i][j] for j in ORDER] for i in ORDER],
            "The reordered height form must be the fixed Hessian")
    indices = (0,2,3,6)
    require(fmpz_mat(integer_shift).rank()==4 and integer_shift[0][0]<0
            and fmpz_mat([[integer_shift[i][j] for j in indices] for i in indices]).det()==1,
            "The fixed form needs rank four and at most two positive directions")
    u,v = lift_columns(h)
    ju,jv = apply(shift,u),apply(shift,v)
    require(dot(u,jv)==dot(v,ju), "The kernel Gram matrix must be symmetric")
    gram = dot(u,ju)*dot(v,jv)-dot(u,jv)**2
    wedge = [u[i]*v[j]-u[j]*v[i] for i,j in combinations(range(14),2)]
    divisor = common_factor(wedge)
    require(bool(divisor), "The polynomial kernel must contain a plane")
    for entry in wedge:
        exact_quotient(entry,divisor)
    primitive = exact_quotient(gram,divisor**2)
    sign_factor = exact_quotient(-3*k,scale)
    # On the root domain den>0, k>0 and scale>0, so this factor is negative.
    return exact_quotient(primitive,-den*sign_factor**5)


def radical_coefficient_count(poly):
    """Clear powers of 24 after d=(u+35+4*sqrt(210))/24."""
    parts = defaultdict(dict)
    for (z,d,t,remaining),value in poly.to_dict().items():
        require(remaining==0, "Expected a polynomial in the chart parameters")
        parts[int(d)][int(z),0,int(t),0]=value
    degree = int(poly.degrees()[1])
    shifted = sum((RING.from_dict(p)*(D+35+4*F)**d*24**(degree-d)
                   for d,p in parts.items()),ZERO) % (F**2-210)
    coefficients = defaultdict(lambda: [0,0])
    for (i,j,k,l),v in shifted.to_dict().items():
        coefficients[int(i),int(j),int(k)][int(l)]=int(v)

    def positive(x,y):
        if x>=0 and y>=0:
            return x>0 or y>0
        if x<=0 and y<=0:
            return False
        if x<0:
            return 210*y*y>x*x
        return x*x>210*y*y

    require(coefficients and all(positive(*a) for a in coefficients.values()),
            "A coefficient in Q(sqrt(210)) must be strictly positive")
    return len(coefficients)


def check_gram_chart(residual):
    # Reuse C,D,E for z,d,Y. Now Y=Ae and W/A=d+e+1.
    a,b,c0,br,cr = parameter_polynomials()
    w = a*(D+1)+E
    y_form = homogenize(residual,((w,w+a*C),(D,ONE),(E,a),(F,ONE)))
    s = C+D+1
    u = s*c0+b*C*(C+D)
    x = s*(c0-br)+b*C*(C+D)-cr
    require(positive_coefficients(x), "Positive lower-bound numerator")
    lo_den = u+a*s**2
    lo_num = br*lo_den+a*s*x
    # Interpolate Y between lo_num/lo_den and u/s with positive parameter E.
    cleared = homogenize(y_form,((C,ONE),(D,ONE),
                         (s*lo_num+E*u*lo_den,(1+E)*s*lo_den),(F,ONE)))
    return radical_coefficient_count(cleared)


def verify():
    numerator,denominator = root_equation()
    check_root_domain(numerator,denominator)
    check_section_square(numerator,denominator)
    checked = check_gram_chart(normalized_kernel_gram(numerator,denominator))
    print(f"Row 4: exact height square and primitive kernel Gram, {checked} positive radical coefficients.")
    print("For a=1/6, b=1/4, every positive d,e,f root with 0<c<1 has a negative definite kernel.")


if __name__ == "__main__":
    verify()
