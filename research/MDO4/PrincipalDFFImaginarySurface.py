"""Exclude every small row-4 root with a=1/6, b=1/4, d=128 (python-flint 0.9.0)."""
from fractions import Fraction as Q
from math import prod

from flint import fmpz_mpoly_ctx

from EliminantSections import exact_quotient
from HoldenTriples import BLOCKS
from IsoclinicGlobal import BASIS, PERMS, dot, exceptional_value, require
from PairedImaginaryWitnesses import apply, hessian
from PrincipalDFFImaginaryCurve import AXES, cramer_kernel
from SectionTree import read_sections


RING = fmpz_mpoly_ctx.get(("c","e","t"), "lex")
C,E,T = RING.gens()
ZERO = RING.constant(0)
ONE = RING.constant(1)
BAND = ((C,1+C), (59+60*E,20+20*E), (T,1+T))
BELOW = ((C,1+C), (59*E,20+20*E), (T,1+T))
ABOVE = ((C,ONE), (3+E,ONE), (T,1+T))
FROM_BAND = ((C,ONE), (59+20*E,20), (T,1+T))


def polynomial_sign(polynomial, substitutions, upper_endpoint=False):
    """Sign on the chart, including e's finite lower and optional upper endpoint."""
    if not polynomial:
        return 0
    degrees = tuple(map(int,polynomial.degrees()))
    transformed = sum((coefficient*prod(numerator**int(i)*denominator**(d-int(i))
        for i,d,(numerator,denominator) in zip(exponents,degrees,substitutions,strict=True))
        for exponents,coefficient in polynomial.to_dict().items()),ZERO)
    terms = transformed.to_dict()
    if not any(k[1] == 0 for k in terms):
        return 0
    if upper_endpoint and not any(k[1] == degrees[1] for k in terms):
        return 0
    if all(a>0 for a in terms.values()):
        return 1
    if all(a<0 for a in terms.values()):
        return -1
    return 0


def section():
    axes,table = read_sections()[6][4]
    require(axes == AXES,"Wrong section")
    coeff = [ZERO for _ in range(3)]
    for (a,b,c,d,e,f),value in table:
        v = 576*Q(value,6**a*4**b)*128**d
        require(v.denominator==1,"Invalid common denominator")
        coeff[f] += int(v)*C**c*E**e
    require(coeff[1] == coeff[0]+coeff[2],"The section must be divisible by 1+f")
    divisor = coeff[0].gcd(coeff[2])
    require(divisor.is_constant() and divisor(0,0,0)>0,"Positive content required")
    n,d = -exact_quotient(coeff[0],divisor),exact_quotient(coeff[2],divisor)
    p = -n+T*(n+d)
    require(p.degrees()[0]==2 and polynomial_sign(exact_quotient(n+d,C*C),FROM_BAND)==1,
            "At a root, (1+f)D=N+D is positive")
    require(polynomial_sign(p,BELOW,True)==1,"Unexpected small-e root")
    require(polynomial_sign(p.subs({0:0}),FROM_BAND)==1
            and polynomial_sign(p.subs({0:1}),ABOVE)==-1,"Quadratic root endpoints")
    require(polynomial_sign(-p.derivative(0),BAND,True)==1
            and polynomial_sign(-p.derivative(1).subs({0:1}),BAND,True)==1,
            "The small roots must continue to e=3")
    return n,d,p


def normalized_height(n,d):
    values = (2*d,3*d,12*C*d,1536*d,12*E*d,12*n)
    gap = [12*d*exceptional_value(PERMS[j],1)+sum(z for z,i in zip(values,AXES)
        if {PERMS[j][r] for r in BLOCKS[i][0]}==set(BLOCKS[i][1])) for j in BASIS]
    j = hessian([ONE]*14)
    k = dot(gap, apply(j,gap))
    cubic = dot(gap,apply(hessian(gap),gap))
    raw = [cubic-3*k*x for x in gap]
    scale = ZERO
    for value in raw:
        scale = scale.gcd(value)
    score = [exact_quotient(value,scale) for value in raw]
    require(scale**2*dot(score,apply(j,score))==9*k**3,"Incorrect normalized quadratic height")
    return k,scale,score,j


def kernel_gram(score,j):
    # The omitted coordinates 1 and 8 yield a single nonsingular chart along the graph.
    order = [i for i in range(14) if i not in (1,8)]+[1,8]
    matrix = hessian(score)
    h = [[matrix[i][k] for k in order] for i in order]
    form = [[j[i][k] for k in order] for i in order]
    delta,first,second = cramer_kernel(h)
    def primitive(v):
        divisor = ZERO
        for z in v:
            divisor = divisor.gcd(ZERO+z)
        return [exact_quotient(ZERO+z,divisor) for z in v]
    first,second = primitive(first),primitive(second)
    require(not any(apply(h,first)+apply(h,second)), "Both columns must satisfy all Hessian rows")
    ju,jv = apply(form,first),apply(form,second)
    a,b,v = dot(first,ju),dot(first,jv),dot(second,jv)
    return delta,a,a*v-b*b


def nonzero_resultant(p,f,chart):
    resultant = p.resultant(f,0)
    if not resultant:
        return False
    coeff,factors = resultant.factor()
    require(resultant==coeff*prod((r**k for r,k in factors),start=ONE),"Resultant factorization")
    return all(polynomial_sign(r,chart)!=0 for r,_ in factors)


def finite_band_linear_factor(l,d):
    a = l.derivative(0)
    b = -l.subs({0:0})
    require(l == a*C-b and polynomial_sign(a,BAND,True)==1
            and polynomial_sign(b,BAND,True)==1,"Positive affine denominator")
    # For r=b/a<=c<1 we have a-b>0. D(r)<0 then contradicts D(c)>0.
    at_root = sum((z*b**i*a**(2-i)*E**j*T**t
                   for (i,j,t),z in d.to_dict().items()),ZERO)
    quotient = exact_quotient(-at_root,a-b)
    require(quotient == 11734305625*(E+129)**2, "Incorrect linear-factor identity")
    require(polynomial_sign(quotient,BAND,True)==1
            and polynomial_sign(-d.derivative(0),BAND,True)==1,"Incorrect ordering of L and D")


def evaluate(polynomial,c,e,t=Q(0)):
    return sum(int(v)*c**int(i)*e**int(j)*t**int(k) for (i,j,k),v in polynomial.to_dict().items())


def verify():
    n,d,p = section()
    k,scale,score,j = normalized_height(n,d)
    pivot,first,det = kernel_gram(score,j)
    # Distinct factors of the four quantities which must be nonzero on the root graph.
    checked = {}
    for poly in (k,scale,pivot,det):
        const,factors = poly.factor()
        require(poly==const*prod((g**m for g,m in factors),start=ONE),"Hessian factorization")
        for factor,_ in factors:
            key = tuple(sorted(factor.to_dict().items()))
            if key in checked:
                continue
            if tuple(map(int,factor.degrees()))==(1,1,0):
                require(nonzero_resultant(p,factor,ABOVE),"Height factor above e=3")
                finite_band_linear_factor(factor,d)
            else:
                require(nonzero_resultant(p,factor,FROM_BAND),"A factor may vanish on the root graph")
            checked[key] = True
    c,e = Q(241,1000),Q(8)
    numerator,denominator = evaluate(n,c,e),evaluate(d,c,e)
    t = numerator/(numerator+denominator)
    require(0<t<1 and evaluate(p,c,e,t)==0 and evaluate(k,c,e)>0 and evaluate(first,c,e)<0
            and evaluate(det,c,e)>0,"Incorrect signs at the rational point on the graph")
    print(f"Row 4: {len(checked)} Hessian factors, exact polynomial resultants and one kernel chart.")
    print("At a=1/6, b=1/4, d=128, all roots with 0<c<1 and e,f>0 have negative definite kernel.")


if __name__ == "__main__":
    verify()
