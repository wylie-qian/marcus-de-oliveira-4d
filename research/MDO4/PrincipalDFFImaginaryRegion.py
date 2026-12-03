"""An exact three-dimensional row-4 root region with a=1/6 and b=1/4."""
from fractions import Fraction
from math import factorial, prod

from flint import fmpz_mpoly_ctx

from EliminantSections import exact_quotient
from HoldenTriples import BLOCKS
from IsoclinicGlobal import BASIS, PERMS, dot, exceptional_value, require
from PairedImaginaryWitnesses import apply, hessian
from PrincipalDFFImaginaryCurve import AXES, cramer_kernel
from SectionTree import read_sections


RING = fmpz_mpoly_ctx.get(("c", "d", "e", "f"), "lex")
C, D, E, F = RING.gens()
ZERO, ONE = RING.constant(0), RING.constant(1)
ORDER = tuple(i for i in range(14) if i not in (1, 8)) + (1, 8)


def common_factor(polynomials):
    factor = ZERO
    for value in polynomials:
        factor = factor.gcd(ZERO + value)
    return factor


def root_equation():
    axes, table = read_sections()[6][4]
    require(axes == AXES, "Incorrect section")
    terms = [ZERO, ZERO, ZERO]
    for (a, b, c, d, e, f), coeff in table:
        k = Fraction(576 * coeff, 6**a * 4**b)
        require(k.denominator == 1, "Nonintegral section coefficient")
        terms[f] += int(k) * C**c * D**d * E**e
    require(terms[1] == terms[0] + terms[2], "Missing factor 1+f")
    content = common_factor((terms[0],terms[2]))
    require(content.is_constant() and content != 0, "Additional section factor")
    return -exact_quotient(terms[0],content), exact_quotient(terms[2],content)


def normalized_height(n, den):
    values = (2*den, 3*den, 12*C*den, 12*D*den, 12*E*den, 12*n)
    g = [12*den*exceptional_value(PERMS[j], 1) + sum(value for value, axis in zip(values, AXES, strict=True)
         if {PERMS[j][i] for i in BLOCKS[axis][0]} == set(BLOCKS[axis][1])) for j in BASIS]
    shift = hessian([ONE]*14)
    k = dot(g, apply(shift, g))
    cubic = dot(g, apply(hessian(g), g))
    raw = [cubic-3*k*z for z in g]
    scale = common_factor(raw)
    score = [exact_quotient(z,scale) for z in raw]
    require(scale**2*dot(score,apply(shift,score)) == 9*k**3, "Incorrect real quadratic value")
    h = hessian(score)
    return ([[h[i][j] for j in ORDER] for i in ORDER],
            [[shift[i][j] for j in ORDER] for i in ORDER], k, scale)


def lift_columns(h):
    # Fix one scalar coefficient of each primitive Cramer column to interpolate
    # consistently at different d. The resulting symbolic kernel is verified below.
    samples = [[], []]
    for d in range(7,18):
        specialized = [[(ZERO+z).subs({1:d}) for z in row] for row in h]
        _, *columns = cramer_kernel(specialized)
        anchors = (-128625*(216*d+205)*(24*d+23)**2,
                   -3001250*(324*d+313)*(24*d+23)**3)
        for side, (column, anchor) in enumerate(zip(columns, anchors, strict=True)):
            content = common_factor(column)
            primitive = [exact_quotient(ZERO+z, content) for z in column]
            entry = primitive[1].to_dict()[(0,0,6+side,0)]
            samples[side].append([exact_quotient(anchor*z,entry) for z in primitive])
    lifted = []
    for rows in samples:
        column = [ZERO]*14
        basis = ONE
        for degree in range(len(rows)):
            for i,x in enumerate(rows[0]):
                column[i] += basis*exact_quotient(x,factorial(degree))
            rows = [[y-x for x,y in zip(first,second,strict=True)] for first,second in zip(rows,rows[1:])]
            basis *= D-(7+degree)
        require(not any(apply(h,column)), "Nonzero full polynomial kernel residual")
        lifted.append(column)
    return lifted


def chart_sign(p):
    # d=4+s, e=3+15/s+t, with s>0, t>=0 and f>0.
    require(p.degrees()[0] == 0, "The resultant must be independent of c")
    n = int(p.degrees()[2])
    terms = sum((v*(D+4)**j*(3*D+15+D*E)**k*D**(n-k)*F**l
                 for (_,j,k,l),v in p.to_dict().items()), ZERO)
    coeff = terms.to_dict()
    require(any(k[2] == 0 for k in coeff), "The chart needs a strict term on its boundary")
    return 1 if all(x>0 for x in coeff.values()) else -1 if all(x<0 for x in coeff.values()) else 0


def evaluate(poly,c,d,e):
    require(poly.degrees()[3] == 0, "Seed calculation requires a polynomial in c,d,e")
    return sum(int(v)*c**int(i)*d**int(j)*e**int(k)
               for (i,j,k,_),v in poly.to_dict().items())


def verify():
    n,den = root_equation()
    p = F*den-n
    require(p.degrees()[0] == 2 and chart_sign(p.subs({0:0})) == 1
            and chart_sign(p.subs({0:1})) == -1, "The small root needs opposite endpoint signs")
    h,shift,k,scale = normalized_height(n,den)
    u,v = lift_columns(h)
    ju,jv = apply(shift,u),apply(shift,v)
    first,mixed,last = dot(u,ju),dot(u,jv),dot(v,jv)
    gram = first*last-mixed**2
    checked = set()
    for polynomial in (den,k,scale,gram):
        unit,factors = polynomial.factor()
        require(polynomial == unit*prod((a**j for a,j in factors),start=ONE), "Factorization")
        for factor,_ in factors:
            key = tuple(sorted(factor.to_dict().items()))
            if key in checked:
                continue
            resultant = p.resultant(factor,0)
            unit,parts = resultant.factor()
            require(resultant != 0 and resultant == unit*prod((r**j for r,j in parts),start=ONE)
                    and all(chart_sign(r) for r,_ in parts), "Resultant may vanish on the root graph")
            checked.add(key)
    seed = (Fraction(241,1000),128,8)
    require(evaluate(n,*seed)/evaluate(den,*seed) > 0 and evaluate(k,*seed) > 0
            and evaluate(first,*seed) < 0 and evaluate(gram,*seed) > 0, "Incorrect seed signature")
    print(f"Row 4: 28 polynomial kernel equations and {len(checked)} nonvanishing Hessian factors.")
    print("For d>4, (d-4)(e-3)>=15 and f>0, the unique small root has a negative definite kernel.")


if __name__ == "__main__":
    verify()
