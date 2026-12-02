"""Verify the five-axis restriction with two singletons and three crossed pairs."""

from fractions import Fraction

from HoldenFiveCycles import combine, combined_pencil
from HoldenFourAxes import two_singletons_pair
from HoldenTriples import BLOCKS, block_directions
from IsoclinicGlobal import CONTACTS, require
from IsoclinicGlobalClassical import DEGREE, SCALE, certificate_data, lattice, matching_polynomial_value


AXES = (3, 4, 7, 9, 12)


def factorization(a, b, c, d, f):
    pair = (1+a)*(1+b)
    triple = two_singletons_pair(a,b,d)
    positive = pair+c*(1+b+d+f)+d*(1+f)+f*(1+a)
    mixed = ((pair+(1+b)*c+(1+a)*f)*triple
             + pair*(d*(a*c+b*f)+c*f)+c*d*f*(a-b)**2)
    return 4*positive*mixed


def verify():
    require(DEGREE == 9 and Fraction(2*DEGREE, SCALE) < Fraction(1, 16),
            "The interpolation grid must stay in the positive reference component")
    require(tuple(CONTACTS[i] for i in AXES) == ("1423", "3241", "3142", "4312", "4123"),
            "Incorrect axis labels")
    require(tuple(BLOCKS[i] for i in AXES) ==
            (((0,), (0,)), ((1,), (1,)), ((0,1), (0,2)), ((0,2), (0,3)), ((0,3), (2,3))),
            "Incorrect singleton or crossed pair labels")
    indices, directions, pencils, shift, _ = certificate_data()
    vectors, matrices = block_directions(indices, directions, pencils)
    selected = (0, *(i+1 for i in AXES))
    vectors = [vectors[i] for i in selected]
    matrices = [matrices[i] for i in selected]
    count = 0
    for point in lattice(len(AXES), DEGREE):
        expected = factorization(*(Fraction(2*k, SCALE) for k in point))
        actual = matching_polynomial_value(combine(vectors,point), combined_pencil(matrices,point), shift)
        require(actual == SCALE**DEGREE*expected, f"Incorrect two-singleton factorization at {point}")
        count += 1
    require(count == 2002, "Incorrect five-axis interpolation grid size")
    print(f"Verified the two-singleton five-axis factorization at {count:,} exact points.")


if __name__ == "__main__":
    verify()
