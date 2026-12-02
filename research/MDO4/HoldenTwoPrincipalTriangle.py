"""Check the two-principal and singleton triangle restriction of the matching equation."""

from collections import Counter
from fractions import Fraction
from math import comb

from HoldenDFFChambers import (
    clear_denominators, double_dcf_chart, verify_budget_relabel, verify_positive_coefficients,
)
from HoldenFiveCycles import add, monomials, multiply, scale
from HoldenTangent import section, verify_reference
from HoldenTriples import block_directions
from IsoclinicGlobal import CONTACTS, require
from IsoclinicGlobalClassical import SCALE, certificate_data


AXES = (0,1,3,8,9,11)


def words(text):
    return monomials("abcfdg",text)


def crossed_coefficient(poly, powers):
    return {p[:3]+(0,0,0):v for p,v in poly.items() if p[3:] == powers}


def triangle_chart(poly, large, restrict_height=False):
    """Put sqrt(a) >= sqrt(b), ab < 1 and sqrt(c) between the triangle bounds."""
    one = words("1")
    s,t,v,i,d,j = (words(name) for name in "abcfdg")
    A,T,V = add(one,s),add(one,t),add(one,v)
    if large:
        a_num, a_den = A, one
        b_num, b_den = t, multiply(A,T)
        difference = add(multiply(A,b_den),scale(t,-1))
    else:
        a_num, a_den = one, A
        b_num, b_den = one, multiply(A,T)
        difference = t
    c_num = add(multiply(difference,V),scale(multiply(b_num,v),2))
    c_den = multiply(b_den,V)
    factors = dict(a_num=a_num,a_den=a_den,b_num=b_num,b_den=b_den,
                   c_num=c_num,c_den=c_den,f=i,d=d,g=j)
    substitutions = [dict(a_num=2,a_den=-2),dict(b_num=2,b_den=-2),dict(c_num=2,c_den=-2),
                     dict(f=1),dict(d=1),dict(g=1)]
    if restrict_height:
        factors["cap"] = add(multiply(A,A),scale(one,-1))
        factors["total"] = add(one,i,j)
        for axis in (3,5):
            substitutions[axis].update(cap=1,total=-1)
    return clear_denominators(poly,factors,substitutions)


def range_at_one(poly, axis, reciprocal):
    degree = max(p[axis] for p in poly)
    result = Counter()
    for p,value in poly.items():
        power = degree-p[axis] if reciprocal else p[axis]
        for k in range(power+1):
            result[p[:axis]+(k,)+p[axis+1:]] += value*comb(power,k)
    return {p:v for p,v in result.items() if v}


def require_nonnegative(poly):
    require(all(value >= 0 for value in poly.values()), "A triangle polynomial has a negative coefficient")


def verify_quartic_group(poly):
    # The only potentially negative cross monomial below degree five is f^2*d*g.
    left, middle, right = (crossed_coefficient(poly,p) for p in ((2,2,0),(2,1,1),(2,0,2)))
    remaining = {p:v for p,v in poly.items() if p[3:] not in ((2,2,0),(2,1,1),(2,0,2))}
    first = add(middle,scale(multiply(words("a"),left),2))
    second = add(multiply(words("a"),middle),scale(right,2))
    for large in (False,True):
        for item in (remaining,left,right,first):
            require_nonnegative(triangle_chart(item,large))
    require_nonnegative(triangle_chart(second,False))

    large = triangle_chart(second,True)
    for axis,reciprocal in ((0,False),(1,True),(2,True)):
        require_nonnegative(range_at_one(large,axis,reciprocal))
    determinant = add(scale(multiply(left,right),4),scale(multiply(middle,middle),-1))
    residual = triangle_chart(determinant,True)
    for axis,reciprocal in ((0,True),(1,False),(2,False)):
        residual = range_at_one(residual,axis,reciprocal)
    require_nonnegative(residual)


def verify_crossed_degrees(q):
    require(q == {(p[1],p[0],p[2],p[3],p[5],p[4]):v for p,v in q.items()},
            "The two principal and crossed axes must exchange together")
    constant = multiply(multiply(words("1 a b ab"),words("1 c")),words("1 c"))
    constant = multiply(constant,add(words("1 c"),scale(words("ab"),-1)))
    require(crossed_coefficient(q,(0,0,0)) == constant, "Incorrect strictly positive radial constant")
    top = multiply(multiply(words("dfg"),words("df dg fg")),
                   add(words("aa bb cc"),scale(words("ab ac bc"),-2)))
    lower = {p:v for p,v in q.items() if sum(p[3:]) < 5}
    require(q == add(lower,top), "Incorrect triangle leading coefficient")

    # The second free slot in the DCF chart is the crossed variable f here.
    dcf_order = {(p[0],p[1],p[2],p[4],p[3],p[5]):v for p,v in lower.items()}
    small_faces = (((0,2),(1,2)),((0,2),),((0,),(1,)))
    large_faces = (((0,2),),((0,2),),((0,),))
    for mode,faces in (("small",small_faces),("large",large_faces)):
        for region,vanishing in enumerate(faces):
            verify_positive_coefficients(double_dcf_chart(dcf_order,mode,0,region),vanishing)

    verify_quartic_group(lower)
    verify_positive_coefficients(triangle_chart(q,True,restrict_height=True),((),))


def verify_two_principal_singleton_triangle():
    require(tuple(CONTACTS[i] for i in AXES) == ("2143","3412","1423","2413","4312","2341"),
            "Incorrect triangle contact labels")
    verify_budget_relabel((0,2,3,1),(0,3,9),(1,3,11))
    indices,vectors,pencils,shift,_ = certificate_data()
    vectors,pencils = block_directions(indices,vectors,pencils)
    local = (0,*(i+1 for i in AXES))
    pencils = [pencils[i] for i in local]
    k,cubic,q = section([vectors[i] for i in local],pencils,shift)
    base = words("1 df dg d fg f g")
    require(k == add(base,words("ab"),scale(words("ad bg"),-1)) and cubic == add(base,words("c cf")),
            "Incorrect quadratic and cubic heights")
    verify_crossed_degrees(q)

    divisors = [SCALE]+[2]*len(AXES)
    require(all(value % divisor == 0 for pencil,divisor in zip(pencils,divisors)
                for row in pencil for value in row), "Expected integral ordinary-coordinate pencils")
    pencils = [[[value//divisor for value in row] for row in pencil]
               for pencil,divisor in zip(pencils,divisors)]
    point = (Fraction(1,2),Fraction(1,2),Fraction(1,2),Fraction(777,55),12,12)
    verify_reference(pencils,shift,k,cubic,q,point)
    print("Verified the two-principal singleton triangle and its Hessian reference.")
    return AXES


if __name__ == "__main__":
    verify_two_principal_singleton_triangle()
