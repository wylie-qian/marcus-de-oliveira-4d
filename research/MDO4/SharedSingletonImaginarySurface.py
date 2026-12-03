"""Exact fixed-principal surface certificate for row 5 (python-flint 0.9.0)."""

from fractions import Fraction as Q
from math import prod

from flint import fmpz_mpoly_ctx
from EliminantSections import determinant, exact_quotient
from HoldenTriples import BLOCKS
from IsoclinicGlobal import BASIS, PERMS, exceptional_value, require
from PairedImaginaryWitnesses import apply, dot, hessian
from PrincipalDFFImaginaryCurve import cramer_kernel
from SectionTree import read_sections


RING = fmpz_mpoly_ctx.get(("d", "e", "f"), "lex")
D, E, F = RING.gens()
ZERO, ONE = RING.constant(0), RING.constant(1)
AXES = (0, 1, 2, 3, 7, 9)


def homogenize(polynomial, substitutions):
    """Substitute the three rational coordinates and clear only positive denominators."""
    powers = [
        [p**i * q**(n - i) for i in range(n + 1)]
        for (p, q), n in zip(substitutions, map(int, polynomial.degrees()), strict=True)
    ]
    return sum((coefficient * prod(p[int(i)] for p, i in zip(powers, monomial, strict=True))
                for monomial, coefficient in polynomial.to_dict().items()), ZERO)


def positive_coefficients(polynomial):
    values = polynomial.to_dict().values()
    require(bool(polynomial) and all(c > 0 for c in values), "Expected a positive coefficient certificate")
    return len(polynomial)


def section():
    axes, table = read_sections()[6][5]
    require(axes == AXES, "Unexpected row-5 axes")
    coefficients = [ZERO for _ in range(4)]
    for (a, b, c, d, e, f), value in table:
        coefficient = Q(2304 * value, 2**a * 4**b * 6**c)
        require(coefficient.denominator == 1, "Nonintegral specialized section coefficient")
        coefficients[d] += int(coefficient)*E**e*F**f
    positive_coefficients(coefficients[0])
    positive_coefficients(coefficients[1])
    lead = 384*(6*E*F - E - 3*F + 13)
    require(coefficients[3] == lead, "Incorrect cubic leading coefficient")
    require(coefficients[2] - (1+E)*(1+F)*lead == 768*E*F + 4432*E + 4176*F + 8924,
            "Incorrect quadratic coefficient decomposition")
    return sum((coefficient*D**i for i, coefficient in enumerate(coefficients)), ZERO)


def height(section_polynomial):
    values = (6, 3, 2, 12*D, 12*E, 12*F)
    gap = [12*exceptional_value(PERMS[j], 1) + sum(v for axis, v in zip(AXES, values, strict=True)
           if {PERMS[j][r] for r in BLOCKS[axis][0]} == set(BLOCKS[axis][1])) for j in BASIS]
    shift = hessian([1]*14)
    k = 12*E*F + 10*E + 6*F + 15
    p = 1728*(D + E*F + E + F) + 1764
    require(dot(gap, apply(shift, gap)) == 24*k, "Incorrect quadratic invariant")
    require(dot(gap, apply(hessian(gap), gap)) == 6*p, "Incorrect cubic invariant")
    score = [exact_quotient(p - 12*k*x, 12) for x in gap]
    require(dot(score, apply(shift, score)) == 24*k**3, "The score needs positive quadratic value")
    matrix = [[ZERO + entry for entry in row] for row in hessian(score)]
    require(determinant(matrix, RING) == -(12**12 // 64)*k**12*section_polynomial**2,
            "The height determinant must be the section square up to a nonzero factor")
    return k, shift, matrix


def kernel_sign_polynomials(section_polynomial, k, shift, matrix):
    pivot, raw_u, raw_v = cramer_kernel(matrix)
    scale = 241864704*k**8
    u = [exact_quotient(6*(ZERO+x), scale) for x in raw_u]
    v = [exact_quotient(ZERO+x, scale) for x in raw_v]
    require(u[12] == 6*v[13] and u[13] == v[12] == 0, "Incorrect free coordinates")
    require(pivot == scale*v[13], "Incorrect principal determinant normalization")
    for residual in apply(matrix, u)+apply(matrix, v):
        exact_quotient(residual, section_polynomial)
    ju, jv = apply(shift, u), apply(shift, v)
    a, b, c = dot(u, ju), dot(u, jv), dot(v, jv)
    require(dot(v, ju) == b, "The kernel Gram matrix must be symmetric")
    return (v[13], exact_quotient(a, 24*k**2),
            exact_quotient(a*c-b*b, 48*k**4*v[13]**2))


def verify():
    polynomial = section()
    k, shift, matrix = height(polynomial)
    pivot, first, gram = kernel_sign_polynomials(polynomial, k, shift, matrix)
    # The ring variables E,F now stand for the positive chart coordinates s,r.
    charts = (
        (((D, ONE), (E, 2*(1+E)), (26+25*E+F, 6*ONE)),
         (1+E)*(4*F+100+90*E), (1+E)*(5*F+150+110*E)),
        (((D, ONE), (26+25*E+F, 2*ONE), (E, 6*(1+E))),
         (1+E)*(11*F+250+250*E), (1+E)*(13*F+400+350*E)),
    )
    for number, (substitutions, lo, hi) in enumerate(charts, 1):
        positive_coefficients(lo)
        positive_coefficients(hi-lo)
        # Lower and upper are lo/r and hi/r. The interior uses a positive
        # projective coordinate on the interval between them.
        remainder = ((E, ONE), (F, ONE))
        p = homogenize(polynomial, substitutions)
        lower = positive_coefficients(homogenize(p, ((lo, F), *remainder)))
        upper = positive_coefficients(-homogenize(p, ((hi, F), *remainder)))
        band = ((lo+D*hi, F*(1+D)), *remainder)
        certificates = tuple(positive_coefficients(homogenize(homogenize(x, substitutions), band))
                             for x in (pivot, -first, gram))
        print(f"Chart {number}: strict signs from {lower}, {upper} endpoint coefficients "
              f"and {certificates} pivot and Gram coefficients.")
    print("Row 5: at (a,b,c)=(1/2,1/4,1/6), all positive section roots have a negative definite kernel.")


if __name__ == "__main__":
    verify()
