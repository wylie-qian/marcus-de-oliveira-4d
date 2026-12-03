"""Verify compact height identities in the thirteen rational Fourier coordinates."""

from GaleMatchingPolynomial import (
    FOUR_SETS,
    LINEAR,
    fourier_basis,
    height_coefficients,
    linear_value,
    quartic_terms,
    rectangles,
    signed_polynomial,
)
from EliminantSections import exact_quotient
from IsoclinicGlobal import require


def determinant(z):
    a, b, c, d, e, f, g, h, i = z
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def minor(z, i, j, m, n):
    return z[3*i+m]*z[3*j+n] - z[3*i+n]*z[3*j+m]


def factors(ctx):
    a, b, c, d, *z = ctx.gens()
    length = a+b+c
    p = a*b
    r = d*(c+d)
    k0 = a*a+a*b+b*b-c*c-c*d-d*d
    contrast = z[0]**2-z[2]**2-z[3]**2+z[5]**2
    s = k0+3*(p+r)+contrast
    weights = (a-c, b-d, -a-b+c+d, -a-b-d, a+c+d, b-c, b+c+d, -length, a-d)
    h0 = (a+b)*p-c*r
    diagonal = sum(w*x**2 for w,x in zip(weights,z))
    t = 3*h0+diagonal
    h = 4*determinant(z)-2*h0-2*diagonal

    # The restriction to a+b+c=0 needs only this quintic.
    first = b-d
    second = b+c+d
    det_star = determinant([*z[:7], -z[7], z[8]])
    u = (-contrast*determinant(z)
         -first*(minor(z,0,1,0,1)**2-minor(z,0,1,1,2)**2)
         +second*(minor(z,1,2,0,2)**2-minor(z,0,2,0,2)**2)
         -3*c*minor(z,0,1,0,2)**2 - 2*first*second*det_star
         +first*second*(c*contrast+first*(z[1]**2-z[4]**2)+second*(z[6]**2-z[8]**2))
         +c*first**2*second**2)
    return 4*k0, h, -2*length, s, t, 96*u


def verify_cubic_gradient(basis, k, ell):
    """Collect the cubic height coefficient before expanding its rectangle constants."""
    scores = [linear_value(basis, row) for row in LINEAR]
    constant = rectangles(scores)
    shifted = rectangles([sum(row)-score for score,row in zip(scores,LINEAR)])
    slope = {cut: shifted[cut]-constant[cut] for cut in FOUR_SETS}
    gradient = {cut: 0 for cut in FOUR_SETS}
    for sign, ((i,j),(m,n),(p,q)) in quartic_terms():
        left = slope[i]*slope[j]
        middle = slope[m]*slope[n]
        right = slope[p]*slope[q]
        common = left-middle-right
        for (a,b), value in (((i,j), 2*common), ((m,n), -2*common-4*right),
                                ((p,q), -2*common-4*middle)):
            gradient[a] += sign*slope[b]*value
            gradient[b] += sign*slope[a]*value

    plus = (10,13,19,21,22,24,26,29)
    minus = (9,11,12,14,20,23,25,27,28,30)
    weights = {cut: int(i in plus)-int(i in minus) for i,cut in enumerate(FOUR_SETS)}
    require(all(gradient[cut] == -8*ell*k*weights[cut] for cut in FOUR_SETS),
            "factored gradient of the height-cubic coefficient")
    require(sum(weights[cut]*constant[cut] for cut in FOUR_SETS) == 3*k,
            "signed sum of the rectangle constants")


def verify():
    basis = fourier_basis()
    k, h, ell, (a, b, c, e) = height_coefficients(basis)
    ctx = k.context()
    kk, hh, ll, s, t, u = factors(ctx)
    require((k,h,ell) == (kk,hh,ll), "Fourier invariant formulas")
    verify_cubic_gradient(basis, k, ell)
    require(c == k*(24*k*s-48*ell*t), "quadratic coefficient")
    require(e == -24*ell*k*k, "cubic coefficient")

    # R = ell*(A7 + height*B6 - 48*height^2*k*t - 24*height^3*k^2)
    #     + (k*height-h)*(-u + 24*height*k*s).
    remainder = divmod(a, ell)[1]
    require(remainder != 0, "nontrivial constant coefficient remainder")
    a7 = exact_quotient(a-h*u, ell)
    b6 = exact_quotient(b+k*u+24*h*k*s, ell)
    require(ell*a7+h*u == a and ell*b6-k*u-24*h*k*s == b, "entire height decomposition")
    q = exact_quotient(-k*a7-h*b6+48*h*h*t+24*h*h*h, ctx.constant(12))
    require(q == signed_polynomial(basis)[0], "degree-nine consequence")
    print("All four compact height coefficients verified in thirteen independent variables.")
    print(f"Term counts: A modulo ell {len(remainder)}, u {len(u)}, A7 {len(a7)}, B6 {len(b6)}, q {len(q)}.")


if __name__ == "__main__":
    verify()
