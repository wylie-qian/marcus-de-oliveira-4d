"""Exact height-pencil identities on the five four-cycle axes."""

from fractions import Fraction
from math import comb, factorial

from BlockCone import row_reduce
from HoldenTriples import block_directions
from IsoclinicGlobal import CONTACTS, require
from IsoclinicGlobalClassical import (
    DEGREE, SCALE, certificate_data, determinant, lattice, matching_polynomial_value, quadratic,
)


def monomials(variables, words):
    return {tuple(word.count(x) for x in variables): 1 for word in words.split()}


def add(*polynomials):
    result = {}
    for polynomial in polynomials:
        for index, coefficient in polynomial.items():
            result[index] = result.get(index, 0) + coefficient
    return {index: value for index, value in result.items() if value}


def scale(polynomial, multiplier):
    return {index: coefficient*multiplier for index, coefficient in polynomial.items()}


def multiply(a, b):
    result = {}
    for left, u in a.items():
        for right, v in b.items():
            degree = tuple(i+j for i,j in zip(left,right))
            result[degree] = result.get(degree, 0) + u*v
    return {index: value for index, value in result.items() if value}


def divide_exact(dividend, divisor):
    """Integer multivariate division with graded lexicographic order."""
    leading = max(divisor, key=lambda index: (sum(index), index))
    remainder, quotient = dict(dividend), {}
    while remainder:
        top = max(remainder, key=lambda index: (sum(index), index))
        powers = tuple(i-j for i,j in zip(top,leading))
        require(min(powers) >= 0, "Expected exact polynomial division")
        coefficient, left = divmod(remainder[top], divisor[leading])
        require(left == 0, "Expected an integer quotient")
        quotient[powers] = coefficient
        for index, value in divisor.items():
            degree = tuple(i+j for i,j in zip(index,powers))
            remainder[degree] = remainder.get(degree, 0)-coefficient*value
            if remainder[degree] == 0:
                del remainder[degree]
    return quotient


def evaluate(polynomial, point):
    result = 0
    for powers, coefficient in polynomial.items():
        term = coefficient
        for value, exponent in zip(point,powers):
            term *= value**exponent
        result += term
    return result


def section_polynomials():
    p0 = monomials("abcd", "1 a b c d ab ac ad bc bd cd abc abd acd bcd")
    p1 = monomials("abcd", "1 a b c d ab ac bd cd")
    denominator = add(scale(monomials("abcd", "abcd"), 4), scale(p1,-1))
    p = {**{powers+(0,): value for powers,value in p0.items()},
         **{powers+(1,): value for powers,value in p1.items()}}
    q_factor = add(p,scale(monomials("abcde","abcde"),-4))
    k = scale(monomials("abcde", "1 a b c d e ac ad ae bc bd be ce de"),2)
    return p0, denominator, p, q_factor, k


def combine(data, weights):
    return [row[0]+sum(value*x for value,x in zip(weights,row[1:]) if value)
            for row in zip(*data)]


def combined_pencil(matrices, weights):
    return [combine([matrix[row] for matrix in matrices],weights) for row in range(14)]


def interpolation(samples, degree):
    # First find the Newton coefficients by forward differences.
    def transform(data, axis, entry, lower):
        result = {}
        for powers in data:
            power = powers[axis]
            bound = degree-(sum(powers)-power)
            terms = range(power+1) if lower else range(power,bound+1)
            prefix, suffix = powers[:axis], powers[axis+1:]
            result[powers] = sum(entry(power,j)*data[prefix+(j,)+suffix] for j in terms)
        return result

    for axis in range(5):
        samples = transform(samples,axis,lambda k,j: (-1)**(k-j)*comb(k,j),True)

    # Convert the Newton factors to ordinary powers with common denominators.
    falling = [(1,)]
    for i in range(degree):
        row = falling[-1]
        falling.append(tuple(a-i*b for a,b in zip((0,)+row,row+(0,))))
    fac = factorial(degree)
    table = [[falling[j][i]*(fac//factorial(j)) if i<=j else 0 for j in range(degree+1)]
             for i in range(degree+1)]
    for axis in range(5):
        samples = transform(samples,axis,lambda i,j: table[i][j],False)
    denominator = fac**5
    require(all(value % denominator == 0 for value in samples.values()), "Noninteger height coefficient")
    return {powers: value//denominator for powers,value in samples.items() if value}


def height_coefficients(vectors, pencils, shift, k, c):
    def determinant_at(height, pencil):
        return determinant([[height*x-y for x,y in zip(a,b)] for a,b in zip(shift,pencil)])

    second, third = {}, {}
    for point in lattice(5,12):
        vector = combine(vectors,point)
        pencil = combined_pencil(pencils,point)
        require(quadratic(shift,vector) == evaluate(k,point) and
                quadratic(pencil,vector) == evaluate(c,point), "Incorrect quadratic or cubic restriction")
        f0 = determinant_at(0,pencil)
        f1 = determinant_at(1,pencil)
        fm = determinant_at(-1,pencil)
        f2 = determinant_at(2,pencil)
        second[point], rem = divmod(f1+fm-2*f0,2)
        require(rem == 0, "Incorrect even height coefficient")
        third[point], rem = divmod(f2-f0-(f1-fm)-4*second[point],6)
        require(rem == 0, "Incorrect cubic height coefficient")
    return interpolation(second,12), interpolation(third,12)


def verify_reference_kernel(vectors,pencils,shift,k,p):
    point = (2,2,2,2,Fraction(5,3))
    require(evaluate(p,point) == 4*2**4*point[4], "The reference must lie on the matching zero locus")
    height = 2*evaluate(p,point)/evaluate(k,point)
    pencil = combined_pencil(pencils,point)
    hessian = [[height*x-y for x,y in zip(a,b)] for a,b in zip(shift,pencil)]
    reduced, pivots = row_reduce(hessian)
    free = [i for i in range(14) if i not in pivots]
    require(len(free) == 2, "Expected a two-dimensional kernel at the reference")
    basis = []
    for col in free:
        vector = [Fraction(i==col) for i in range(14)]
        for i,pivot in enumerate(pivots):
            vector[pivot] = -reduced[i][col]
        basis.append(vector)
    a,b = basis
    plus = [x+y for x,y in zip(a,b)]
    ka,kb = quadratic(shift,a),quadratic(shift,b)
    kab = (quadratic(shift,plus)-ka-kb)/2
    require((ka,kab,kb) == (Fraction(-9,2),Fraction(-9,4),Fraction(-9,4)),
            "Incorrect kernel form at the reference")
    require(ka < 0 and ka*kb-kab**2 > 0, "The reference restriction must be negative definite")


def verify():
    require(CONTACTS[7:13] == ("3142", "2413", "4312", "3421", "2341", "4123"),
            "Incorrect four-cycle coordinates")
    indices, directions, pencils, shift, actions = certificate_data()
    require({action[12] for action in actions} == set(range(7,13)),
            "Expected all omitted four-cycles to be equivalent")
    vectors, pencils = block_directions(indices,directions,pencils)
    vectors = [vectors[0]]+vectors[8:13]
    pencils = [pencils[0]]+pencils[8:13]

    p0, denominator, p, q_factor, k = section_polynomials()
    require(Fraction(2*DEGREE,SCALE) < Fraction(1,16), "The matching grid must stay near the reference")
    for point in lattice(5,DEGREE):
        vector = combine(vectors,point)
        pencil = combined_pencil(pencils,point)
        coordinates = [Fraction(2*power,SCALE) for power in point]
        expected = 4*evaluate(p,coordinates)*evaluate(q_factor,coordinates)
        require(matching_polynomial_value(vector,pencil,shift) == SCALE**DEGREE*expected,
                "Incorrect restriction of the degree-nine matching polynomial")

    # The height grid uses the original, undoubled basis vectors.
    scales = [SCALE]+[2]*5
    require(all(x % s == 0 for s,v in zip(scales,vectors) for x in v) and
            all(x % s == 0 for s,M in zip(scales,pencils) for r in M for x in r),
            "Expected an integral undoubled basis")
    vectors = [[x//s for x in v] for s,v in zip(scales,vectors)]
    pencils = [[[x//s for x in r] for r in M] for s,M in zip(scales,pencils)]
    cubic = scale(p,6)
    f2,f3 = height_coefficients(vectors,pencils,shift,k,cubic)
    require(max(map(sum,f3)) <= 11, "Incorrect total degree of the cubic height coefficient")
    divide_exact(add(scale(multiply(k,f2),3),scale(multiply(cubic,f3),2)),q_factor)
    r = divide_exact(f3,scale(k,-2))

    require(max(index[4] for index in r) <= 2, "Incorrect degree in the fifth axis")
    pieces = [{index[:4]: value for index,value in r.items() if index[4] == i} for i in range(3)]
    restricted = add(multiply(pieces[0],multiply(denominator,denominator)),
                     multiply(pieces[1],multiply(p0,denominator)),
                     multiply(pieces[2],multiply(p0,p0)))
    abcd = monomials("abcd","abcd")
    first = add(scale(abcd,4),monomials("abcd","abc abd acd ad bcd bc"))
    last = add(scale(multiply(abcd,monomials("abcd","ac ad a bc bd b c d")),4),scale(abcd,6),
               scale(monomials("abcd","ac aac acc aacc bd bbd bdd bbdd"),-1))
    require(restricted == multiply(multiply(first,p0),last), "Incorrect factor of the restricted height term")
    verify_reference_kernel(vectors,pencils,shift,k,p)
    print("Verified the five-cycle restriction, the cubic height coefficient, and the reference kernel.")


if __name__ == "__main__":
    verify()
