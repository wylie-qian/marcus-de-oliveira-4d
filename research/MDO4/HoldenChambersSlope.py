"""Verify an affine slope certificate for one six-axis contact class."""

from HoldenChambers import linear_combination
from HoldenSubface import multiply, representatives
from IsoclinicGlobal import require


AXES = (0,3,5,7,10,11)
FACE = (0,3,5,10,11)


def verify_slope(sections, known, representative=None):
    if representative is None:
        representative = representatives()
    require(representative(FACE) in known, "The deleted-axis slice must be positive")

    zero = (0,)*6
    one = {zero:1}
    a,b,c,d,e,f = ({tuple(int(i == j) for i in range(6)):1} for j in range(6))

    def product(*values):
        result = one
        for value in values:
            result = multiply(result,value)
        return result

    def add(*values):
        return linear_combination(*[(1,value) for value in values])

    def subtract(left,right):
        return linear_combination((1,left),(-1,right))

    def restrict(poly):
        return {powers:value for powers,value in poly.items() if powers[3] == 0}

    s = add(a,b)
    gap_square = product(subtract(c,s),subtract(c,s))
    c2 = product(c,c)
    constant = product(add(one,a),add(one,b),add(one,c),add(one,c))
    e_part = subtract(add(product(add(one,c),add(one,b,product(a,s))),a),product(a,c2))
    f_part = subtract(add(product(add(one,c),add(one,a,product(b,s))),b),product(b,c2))
    remainder = add(constant, product(e,e_part), product(f,f_part))
    slope = add(product(gap_square,e,f), remainder)
    positive = add(one,b,c,d,e,f,product(e,f),product(d,f),product(d,e),
                   product(c,d),product(b,e),product(b,c))
    q = sections(AXES)
    require(q[zero] > 0, "The matching polynomial requires a positive constant")
    p0 = restrict(positive)
    restored = add(restrict(q), linear_combination((q[zero],product(p0,d,slope))))
    require(product(p0,q) == product(positive,restored), "Incorrect slope of the target factor")

    J = subtract(add(c,e),product(a,c,e))
    T = add(product(add(one,b),add(one,c)),product(f,subtract(one,product(b,c))))
    one_minus_c2 = subtract(one,c2)
    certificates = (
        subtract(remainder,product(add(product(a,e),product(b,f)),one_minus_c2)),
        subtract(remainder,add(product(c,J),product(c,T),product(c2,subtract(a,one)))),
        subtract(remainder,add(product(c,T),product(a,c2,subtract(one,e)))),
        subtract(remainder,add(product(c,J),product(b,c2,subtract(one,f)))),
    )
    require(all(all(value >= 0 for value in row.values()) for row in certificates),
            "The slope remainder must have nonnegative coefficients")
    f_positive = add(product(add(one,c),add(one,a)),product(b,s),b,
                     product(b,c,subtract(s,c)))
    reduced_b = subtract(remainder,add(product(c,J),product(f,f_part)))
    require(f_part == f_positive and all(value >= 0 for value in reduced_b.values()),
            "Incorrect slope identity when c is at most b")

    def edge(x):
        nx = subtract(one,x)
        return add(product(c2,nx),product(c,subtract(one,s),nx),product(s,s),
                   product(x,s),s,one)

    base = subtract(constant,gap_square)
    border = add(base,product(e,edge(a)),product(f,edge(b)))
    require(slope == add(product(gap_square,subtract(e,one),subtract(f,one)),border),
            "Incorrect slope identity in the last chamber")
    twice_c = linear_combination((2,c))
    base_remainder = subtract(base,add(product(b,c,add(one,c)),product(s,subtract(twice_c,s))))
    require(all(value >= 0 for value in base_remainder.values()), "Incorrect constant cost bound")
    b2_minus_one = subtract(product(b,b),one)
    left = subtract(product(b,subtract(product(b,c),one)),
                    product(b2_minus_one,subtract(add(c,one),s)))
    right = add(subtract(c,b),product(b2_minus_one,subtract(s,one)))
    require(left == right, "Incorrect scalar comparison for the CCF multiplier")
    print("Verified the affine slope certificate for (0, 3, 5, 7, 10, 11).")
    return {AXES}
