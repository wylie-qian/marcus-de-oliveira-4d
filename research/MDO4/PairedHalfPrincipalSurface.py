"""Verify the entire equal-half principal slice of six-axis section 2."""

from fractions import Fraction
from math import prod

from HoldenSixCycles import kernel_basis
from HoldenTriples import BLOCKS
from IsoclinicGlobal import BASIS, PERMS, bracket_coordinates, exceptional_value, matrix_product, require
from PairedImaginaryWitnesses import apply
from PairedSymmetricSingleton import (
    ONE, X, ZERO, bilinear, congruence, determinant, exp, hessian, positive_coefficients, size,
    substitute,
)
from SectionTree import read_sections


d, e, f, m = X[:4]


def root_coefficients(s, p):
    return (
        12*p + 8*s - 51,
        16*p**2 + 24*p*s + 8*s**2 - 80*p - 94*s - 87,
        32*p**2 + 84*p*s + 52*s**2 + 68*p + 87*s + 36,
    )


def derivative_coefficients(s, p):
    return (
        12*p + 8*s - 2,
        32*p**2 + 48*p*s + 16*s**2 - 68*p - 90*s - 135,
        -64*p**2 - 168*p*s - 104*s**2 - 184*p - 225*s - 117,
    )


def verify_resultant():
    """Use independent variables for the sum and product of the two crossed coordinates."""
    s, p = d, e
    a, b, c = root_coefficients(s, p)
    u, v, w = derivative_coefficients(s, p)
    require(not (substitute(b, (s,ZERO), (ONE,ONE), size(b,2))-8*s**2+94*s+87),
            'First convex endpoint')
    require(not (substitute(b, (s,(51-8*s)*Fraction(1,12)), (ONE,ONE), size(b,2))
                 + Fraction(2,9)*(4*s**2+132*s+621)), 'Sign at the second convex endpoint')
    positive_coefficients(c)

    # This polynomial is the negative Sylvester resultant of
    # a*f^2+b*f-c and u*f^2+v*f+w.
    r = (a*v-b*u)*(b*w+c*v) - (a*w+c*u)**2
    sylvester = [[a,b,-c,ZERO], [ZERO,a,b,-c], [u,v,w,ZERO], [ZERO,u,v,w]]
    require(not (determinant(sylvester)+r), 'Check the resultant formula by a four-dimensional determinant')
    degrees = size(r, 2)
    threshold = Fraction(51,8)
    upper = substitute(r, (threshold+s,p), (ONE,ONE), degrees)
    lower = substitute(r, (threshold*s,Fraction(51,12)+(1+s)*p), (1+s,1+s), degrees)
    for chart in (upper, lower):
        positive_coefficients(chart)
        require(chart.terms.get(0,0)>0, 'A strictly positive constant covers the chart boundaries')


def involution_bases():
    _, _, _, values = bracket_coordinates()
    indices = {p:i for i,p in enumerate(PERMS)}
    swap = (0,1,3,2)
    action = [values[indices[tuple(swap[p.index(swap[i])] for i in range(4))]]
              for p in (PERMS[j] for j in BASIS)]
    identity = [[int(i==j) for j in range(14)] for i in range(14)]
    require(matrix_product(action, action)==identity, 'The matching-coordinate action is an involution')
    bases = []
    for sign in (1,-1):
        basis, _ = kernel_basis([[u-sign*v for u,v in zip(r,s,strict=True)]
                                 for r,s in zip(action,identity,strict=True)])
        require(all(x.denominator==1 for row in basis for x in row), 'Integral eigenspace basis')
        bases.append([[int(x) for x in row] for row in basis])
    require([len(b) for b in bases]==[10,4], 'The involution splits the fourteen coordinates')
    return action, bases


def blocks(matrix, bases):
    positive, negative = bases
    form = congruence(matrix, positive+negative)
    require(not any(form[i][j] for i in range(10) for j in range(10,14)),
            'The eigenspaces must be orthogonal for the Hessian form')
    return [r[:10] for r in form[:10]], [r[10:] for r in form[10:]]


def shifted_pencil(shift, gap):
    return [[m*x-y for x,y in zip(r,s,strict=True)] for r,s in zip(shift,gap,strict=True)]


def evaluate(poly, point):
    require(all(all(exp(code,i)==0 for i in range(len(point),len(X))) for code in poly.terms),
            'Every variable with a nonzero exponent must have a value')
    return sum(c*prod(x**exp(code,i) for i,x in enumerate(point)) for code,c in poly.terms.items())


def verify():
    axes, terms = read_sections()[6][2]
    require(axes==(0,1,2,3,4,9), 'Coordinate order of six-axis section 2')
    coefficients = (Fraction(1,2),)*3 + (d,e,f)
    g = [ZERO + exceptional_value(PERMS[j],1) +
         sum(v for v,i in zip(coefficients,axes,strict=True)
             if {PERMS[j][r] for r in BLOCKS[i][0]}==set(BLOCKS[i][1])) for j in BASIS]
    a, b, c = root_coefficients(d+e, d*e)
    q = a*f**2+b*f-c
    factor = 4*d*e+4*(d+e)+3
    section = sum(v*prod(x**k for x,k in zip(coefficients,powers,strict=True)) for powers,v in terms)
    require(not (64*section + factor*q), 'Normalized matching factor on the equal-half slice')

    j, hg = hessian([ONE]*14), hessian(g)
    k, n = Fraction(7,4)+f*Fraction(1,2), Fraction(9,8)+d+e+d*e+f
    require(not any(apply(j,[1]*14)), 'Constant direction is in the kernel of J')
    require(not (bilinear(j,g,g)-2*k), 'Quadratic height denominator')
    require(not (bilinear(hg,g,g)-6*n), 'Cubic height numerator')

    action, bases = involution_bases()
    require(not any(x-y for x,y in zip(apply(action,g),g,strict=True)), 'The gap is invariant')
    j_plus, j_minus = blocks(j,bases)
    hg_plus, hg_minus = blocks(hg,bases)
    minor_direction = (0,1,-1,-1)
    require(not any(j_minus[i][l]+2*x*y for i,x in enumerate(minor_direction)
                    for l,y in enumerate(minor_direction)), 'J is nonpositive on the minus eigenspace')

    plus = determinant(shifted_pencil(j_plus, hg_plus))
    minus = determinant(shifted_pencil(j_minus, hg_minus))
    at_height = (d,e,f,n), (ONE,ONE,ONE,k)
    require(not (4*substitute(plus,*at_height,(*size(plus,3),2))-k*factor**2*q),
            'Ten-dimensional determinant identity at the common height')
    require(not (substitute(minus,*at_height,(*size(minus,3),1))+q),
            'Four-dimensional determinant identity at the common height')
    u, v, w = derivative_coefficients(d+e,d*e)
    derivative = plus.derivative(3)
    require(not (substitute(derivative,*at_height,(*size(derivative,3),1))-k*factor*(u*f**2+v*f+w)),
            'Ten-dimensional derivative in the height direction')
    verify_resultant()

    reference = (4,4,Fraction(19,5))
    require(evaluate(q,reference)==0 and evaluate(a,reference)>0, 'Reference lies on the positive root graph')
    height = evaluate(n,reference)/evaluate(k,reference)
    point = (*reference,height)
    matrix = [[evaluate(p,point) for p in row] for row in shifted_pencil(j_plus,hg_plus)]
    kernel, _ = kernel_basis(matrix)
    require(len(kernel)==1, 'The positive eigenspace has a one-dimensional kernel at the reference')
    form = [[evaluate(p,reference) for p in row] for row in j_plus]
    v = kernel[0]
    require(sum(x*y for x,y in zip(v,apply(form,v),strict=True))<0,
            'J is negative on the reference kernel')
    print('Verified the entire row-2 equal-half principal slice, including all crossed boundaries.')


if __name__ == '__main__':
    verify()
