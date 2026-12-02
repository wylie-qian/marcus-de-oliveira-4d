"""Check the simple spectral root on the 2143,3412,4321,3142,4312,4123 slice."""

from collections import Counter
from fractions import Fraction

from HoldenFiveCycles import add, monomials, multiply, scale
from HoldenFourAxes import multinomial_terms
from HoldenPrincipalProjection import large_monomial, opposite_facets, simplex_monomial
from HoldenTangent import section, verify_reference
from HoldenTriples import block_directions
from IsoclinicGlobal import CONTACTS, require
from IsoclinicGlobalClassical import SCALE, certificate_data


AXES = (0,1,2,7,9,12)


def verify_radial_coefficients(q):
    """The first five coefficients are nonnegative on the principal projection."""
    degree = max(sum(p[3:]) for p in q)
    require(degree == 5, "Expected fifth degree in the three crossed variables")
    pieces = [{p:v for p,v in q.items() if sum(p[3:]) == m} for m in range(degree+1)]
    for m, row in enumerate(pieces[:5]):
        principal_degree = max(sum(p[:3]) for p in row)
        for cell in opposite_facets(3)+list(range(3)):
            coefficients = Counter()
            for p,v in row.items():
                if isinstance(cell,int):
                    transformed = large_monomial(p[:3],principal_degree,cell)
                else:
                    transformed = simplex_monomial(p[:3],principal_degree,cell)
                for e,k in transformed.items():
                    coefficients[e+p[3:]] += v*k
            require(min(coefficients.values()) >= 0 and (m or coefficients[(0,)*6] > 0),
                    "Incorrect radial coefficient on a principal chamber")
    triangle = add(monomials("abcdef","aa bb cc"),scale(monomials("abcdef","ab ac bc"),-2))
    leading = monomials("abcdef","ddeef ddeff deeff")
    require(pieces[5] == multiply(triangle,leading), "Incorrect triangle factor")


def verify_height_region(q):
    # With a=1+s, use d=s*u/(1+u+v), f=s*v/(1+u+v), and
    # the large principal parametrization for b,c. The remaining e is free.
    principal_degree = max(sum(p[:3]) for p in q)
    crossed_degree = max(p[3]+p[5] for p in q)
    coefficients = Counter()
    for p,value in q.items():
        used = p[3]+p[5]
        for (s,b,c),v in large_monomial(p[:3],principal_degree,0).items():
            for (i,j),w in multinomial_terms(crossed_degree-used,2):
                coefficients[s+used,b,c,p[3]+i,p[4],p[5]+j] += value*v*w
    require(min(coefficients.values()) >= 0 and coefficients[(0,)*6] > 0,
            "The root must avoid the nonpositive-height region")


def verify():
    indices, vectors, pencils, shift, actions = certificate_data()
    require(tuple(CONTACTS[i] for i in AXES) == ("2143","3412","4321","3142","4312","4123"),
            "Incorrect projected slice labels")
    require(any(tuple(g[i] for i in AXES) == (1,2,0,9,12,7) for g in actions),
            "Cyclic relabeling must preserve the whole slice")
    vectors, pencils = block_directions(indices, vectors, pencils)
    selected = (0,*(i+1 for i in AXES))
    local_pencils = [pencils[i] for i in selected]
    k, p, q = section([vectors[i] for i in selected],local_pencils,shift)
    expected_k = add(monomials("abcdef","1 ab ac bc d e f de df ef"),
                     scale(monomials("abcdef","ae bf cd"),-1))
    require(k == expected_k and p == monomials("abcdef","1 abc d e f de df ef"),
            "Incorrect height polynomials")
    verify_radial_coefficients(q)
    verify_height_region(q)
    scales = [SCALE]+[2]*6
    require(all(value % divisor == 0 for matrix,divisor in zip(local_pencils,scales)
                for row in matrix for value in row), "Expected integral unit pencils")
    local_pencils = [[[v//d for v in row] for row in matrix]
                     for matrix,d in zip(local_pencils,scales)]
    verify_reference(local_pencils,shift,k,p,q,(Fraction(1,2),)*3+(12,)*3,omitted=(1,2))
    print("Verified the triangle condition for the three principal roots, "
          "the positive height, and the reference Hessian.")
    return AXES


if __name__ == "__main__":
    verify()
