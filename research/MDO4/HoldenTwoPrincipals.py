"""Verify the two-principal five-axis restrictions and the scaled coefficients."""

from collections import Counter
from fractions import Fraction
from math import comb

from HoldenFiveCycles import add, combine, combined_pencil, interpolation, monomials, multiply, scale
from HoldenTriples import BLOCKS, block_directions
from IsoclinicGlobal import CONTACTS, require
from IsoclinicGlobalClassical import DEGREE, SCALE, certificate_data, lattice, matching_polynomial_value


FIRST = (0, 1, 3, 4, 9)
SECOND = (0, 1, 3, 9, 10)


def first_polynomial(a, b, c, d, f):
    r = a*b
    u = 1-r
    v, p = c+d, c*d
    K = 1+v+p
    W = K+f
    T = K+f*(1-p)
    L = T+r*(v-r)
    G = ((p+2-u-v)*f*f+(p*(4-2*u-v)+v*(2-u-v)+2)*f+(u+v)*K)
    return 4*(K*(W*L+a*G+a*a*f*T)+b*(p+v+u)*W*W)


def second_parts(a, c, d, f, u):
    W = 1+c+d
    L0 = ((2-u)*c*c*(1+f)+c*d*(1+f)+(3-u)*c*f+(2+u-u*u)*c
          +(u*u-2*u+2)*d*f+d+f+2*u-u*u)
    L1 = c*(1+f)*(1-d)+u*d*f+(2-u)*(d+f)+u
    L2 = c*(d*d*f-d*f+d+f)+(1+d)*(d+f-2*d*f)
    return W*L0+a*(1+c)*W*L1+a*a*(1+c)*L2, (c+u)*(1+f)*W*W


def second_polynomial(a, b, c, d, f):
    base, other = second_parts(a,c,d,f,1-a*b)
    return 4*(1+f)*(base+b*other)


def verify_restrictions():
    require(DEGREE == 9 and Fraction(2*DEGREE, SCALE) < Fraction(1,16),
            "The interpolation grid must stay in the positive reference component")
    labels = (("2143","3412","1423","3241","4312"), ("2143","3412","1423","4312","3421"))
    block_labels = (
        (((0,1),(0,1)), ((0,2),(0,2)), ((0,),(0,)), ((1,),(1,)), ((0,2),(0,3))),
        (((0,1),(0,1)), ((0,2),(0,2)), ((0,),(0,)), ((0,2),(0,3)), ((0,2),(1,2))),
    )
    indices, directions, pencils, shift, _ = certificate_data()
    vectors, matrices = block_directions(indices, directions, pencils)
    points = tuple(lattice(5, DEGREE))
    require(len(points) == 2002, "Incorrect five-axis interpolation grid size")
    for axes, names, blocks, formula in zip((FIRST,SECOND),labels,block_labels,
                                           (first_polynomial,second_polynomial)):
        require(tuple(CONTACTS[i] for i in axes) == names, "Incorrect permutation labels")
        require(tuple(BLOCKS[i] for i in axes) == blocks, "Incorrect block labels")
        take = (0, *(i+1 for i in axes))
        vec = [vectors[i] for i in take]
        mat = [matrices[i] for i in take]
        for point in points:
            expected = formula(*(Fraction(2*k,SCALE) for k in point))
            actual = matching_polynomial_value(combine(vec,point), combined_pencil(mat,point), shift)
            require(actual == SCALE**DEGREE*expected, f"Incorrect restriction {axes} at {point}")
    print("Verified both five-axis restrictions at 2,002 exact points each.")


def scaled_polynomial(a, c, d, f, u):
    if u == 0:
        return a*(2*c+d+f+2+a*(c+2*d+2*f+1)+a*a*(d+f))+1+c
    base, other = second_parts(a,u*c,u*d,u*f,u)
    result, remainder = divmod(a*base+(1-u)*other,u)
    require(remainder == 0, "The scaled expression must be an integer polynomial")
    return result


def generators():
    # Here c, d and f are the three scaled coefficients from the proof.
    def terms(words):
        return monomials("acdf", words)

    return {
        "delta": add(terms("1 a d f df"), scale(terms("adf"),-1)),
        "joint": add(terms("c d"), scale(terms("acd"),-1)),
        "three": add(terms("1 a d f ad af aad aaf df adf"), scale(terms("aadf"),-2)),
        "square": add(terms("1 aa"), scale(terms("a"),-2)),
    }


# The integer multipliers below apply after multiplying each coefficient by 12.
MULTIPLIERS = {
    1: {"three": (("a",6),)},
    2: {"delta": (("ad",12),), "three": (("a",24),("ad",12),("ac",12))},
    3: {
        "delta": (("cd",3),),
        "joint": (("d",3),("ad",3),("acd",12),("acc",12),("aacf",4)),
        "three": (("d",8),("cd",9),("cc",8),("a",30),("ad",24),("ac",27),("acd",6),("acc",4)),
        "square": (("ddf",4),),
    },
}


def verify_scaled_coefficients():
    samples = {point: scaled_polynomial(*point) for point in lattice(5,12)}
    ordinary = interpolation(samples,12)
    changed = [Counter() for _ in range(5)]
    for (*powers, exponent), value in ordinary.items():
        require(exponent <= 4, "Unexpected degree in the principal slack")
        for j in range(exponent,5):
            changed[j][tuple(powers)] += comb(4-exponent,j-exponent)*value
    require(min(changed[0].values()) >= 0 and changed[0][0,0,0,0] == 1,
            "The constant coefficient must be positive")
    G = generators()
    for j, choices in MULTIPLIERS.items():
        remainder = scale(changed[j],12)
        for name, terms in choices.items():
            multiplier = add(*(scale(monomials("acdf",word),value) for word,value in terms))
            remainder = add(remainder,scale(multiply(multiplier,G[name]),-1))
        require(all(value >= 0 for value in remainder.values()),
                f"A negative coefficient remains in the scaled term {j}")
    print("Verified the three middle coefficient certificates after scaling the budget.")


if __name__ == "__main__":
    verify_restrictions()
    verify_scaled_coefficients()
