"""Check four-axis factorizations and identities reducing the support test."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, factorial

from HoldenTriples import block_directions, transpose_action
from IsoclinicGlobal import CONTACTS, require
from IsoclinicGlobalClassical import (
    DEGREE, SCALE, apply_coefficient_transform, certificate_data, falling_factorial_coefficients,
    lattice, matching_polynomial_value,
)


CASES = (
    (0, 1, 2, 3), (0, 1, 2, 7), (0, 1, 3, 9), (0, 1, 9, 10),
    (0, 3, 4, 9), (0, 3, 5, 9), (0, 3, 5, 11), (0, 3, 7, 9), (0, 3, 8, 9),
    (0, 3, 9, 10), (0, 7, 9, 10), (3, 4, 5, 8), (3, 4, 7, 9),
    (3, 4, 9, 10),
)


def three_principal(a, b, c):
    return 1-a*b-a*c-b*c+2*a*b*c


def principal_singleton_pair(a, b, d):
    return a*a*d+(1+a)*(1+b+d)-a*b*d


def principal_two_pairs(a, c, d):
    return (a*a+a+1)*(c+d)+(1+a)+(1+a-2*a*a)*c*d


def two_singletons_pair(b, c, d):
    return (1+b)*(1+c)+d-b*c*d


def factorization(axes, a, b, c, d):
    """Return the positive factor without 4 and the sign-determining factor."""
    match axes:
        case (0, 1, 2, 3):
            s, t, u = a+b+c, a*b+a*c+b*c, a*b*c
            base = (1+a)*(1+b)*(1+c)
            mixed = (base*(three_principal(a,b,c)+d*(3-2*t+3*u)) +
                     d*d*(s*(3-t+u)+3+2*t-t*t+3*u) + d**3*(1+s+t))
            return 1, mixed
        case (0, 1, 2, 7):
            mixed = ((1+c+d)*three_principal(a,b,c) + c*d*(1+c)*(1-a*b))
            return (1+a)*(1+b)*(1+d), mixed
        case (0, 1, 3, 9):
            w = a*a*d+a*d+(1+a+d)*(1-a*b)
            mixed = (b*w + (1+c-a*b)*(principal_singleton_pair(a,c,d)+b*c*(1+a)) +
                     b*(a*a*d*(1+a)+a*c+c*(1+d)))
            return 1+c+d, mixed
        case (0, 1, 9, 10):
            s = a*((1+a)*(c+d)-2*(a-1)*c*d)
            mixed = (1-a*b)*principal_two_pairs(a,c,d)+a*b*s
            return (1+b)*(1+c)*(1+d), mixed
        case (0, 3, 4, 9):
            base = (1+b)*(1+c)+d
            triple = two_singletons_pair(b,c,d)
            shifted = two_singletons_pair(b,c+a,d)
            mixed = base*shifted + a*(c*triple+d*(c*(b-c)+b+1+d*(1+(b-1)*c))+a*d*triple)
            return (1+b)*(1+c), mixed
        case (0, 3, 5, 9):
            mixed = principal_singleton_pair(a,b,d)+c*(1+a)*(1+b+d)
            return (1+b)*(1+c)**2*(1+b+d), mixed
        case (0, 3, 5, 11):
            positive = (1+b)*(1+c)+d
            mixed = two_singletons_pair(b,c,d)+a*positive
            return (1+b)*(1+c)*positive, mixed
        case (0, 3, 7, 9):
            mixed = ((1+b)*principal_singleton_pair(a,b,d) +
                     c*((1+a+b)*(1+d)+a*b+d*((a-b)**2+a*b)))
            return b+(1+c)*(1+d), mixed
        case (0, 3, 8, 9):
            return (1+b)*(1+c)**2*(1+b+d), principal_singleton_pair(a,b,d)
        case (0, 3, 9, 10):
            u = 1+a-a*c
            t0 = (a*a+a+1)*c+a+1
            ell = a*(a-1)*c*(c-1)+2*c+a*a+2*a+2
            mixed = ((1+c)*principal_two_pairs(a,c,d) + b*((1+c)*u+t0+d*ell) +
                     b*b*(1+d)*u)
            return (1+b)*(1+d), mixed
        case (0, 7, 9, 10):
            p = (1+c)*(1+d)
            second = p*((1+a)*p+2*a*c*d)+a*a*(c*c+c*d+d*d+c+d)
            mixed = p*((1+2*b)*principal_two_pairs(a,c,d)+b*a*c*d*(a+2)) + b*b*second
            return 1, mixed
        case (3, 4, 5, 8):
            positive = (1+b)*(1+c)+d
            mixed = two_singletons_pair(b,c,d)+a*positive
            return (1+a)**2*(1+b)*(1+c)*positive, mixed
        case (3, 4, 7, 9):
            mixed = (1+a+c)*two_singletons_pair(a,b,d)+a*(1+a)*c*d
            return (1+b)*((1+a)*(1+b)+c*(1+b+d)+d), mixed
        case (3, 4, 9, 10):
            return (1+a)*(1+b)*(1+d)**2*((1+a)*(1+b)+c), two_singletons_pair(a,b,c)
        case _:
            raise ValueError("Unknown four-axis pattern")


def ordinary_coefficients(samples):
    coeffs = falling_factorial_coefficients()
    fac = factorial(DEGREE)
    for axis in range(4):
        samples = apply_coefficient_transform(samples, axis, lambda k,j: (-1)**(k-j)*comb(k,j), True)
    for axis in range(4):
        samples = apply_coefficient_transform(samples, axis,
            lambda k,j: coeffs[j][k]*(fac//factorial(j)), False)
    return {powers: value*(SCALE//2)**sum(powers) for powers,value in samples.items() if value}


@lru_cache(maxsize=None)
def multinomial_terms(degree, dimension):
    if dimension == 0:
        return [((), 1)]
    return [((j,) + tail, comb(degree,j)*v) for j in range(degree+1)
            for tail,v in multinomial_terms(degree-j, dimension-1)]


def principal_certificate(coeffs, star, others):
    # Replace the other principal coefficients by t_j / (x_star * (1 + sum t)).
    # Clear denominators with the ninth powers of x_star and (1 + sum t).
    result = Counter()
    for powers,value in coeffs.items():
        used = sum(powers[i] for i in others)
        for degrees,scale in multinomial_terms(DEGREE-used, len(others)):
            output = list(powers)
            output[star] += DEGREE-used
            for i,j in zip(others,degrees):
                output[i] += j
            result[tuple(output)] += scale*value
    dimension = len(next(iter(coeffs)))
    anchor = tuple(DEGREE if i==star else 0 for i in range(dimension))
    return min(result.values()) >= 0 and result[anchor] > 0


def verify():
    indices, directions, pencils, shift, actions = certificate_data()
    require(any(action[0]==0 and action[3]==4 and action[4]==3 and action[9]==9 for action in actions),
            "Expected the simultaneous singleton exchange")
    mirror = transpose_action(indices, directions, pencils, shift)
    actions = actions + [tuple(mirror[i] for i in action) for action in actions]
    require(len(set(actions)) == 24, "Expected the full stabilizer of the reference")
    representatives = {min(tuple(sorted(action[i] for i in axes)) for action in actions)
                       for axes in CASES}
    require(len(representatives) == len(CASES), "Duplicated symmetry orbit")
    vectors, matrices = block_directions(indices, directions, pencils)

    @lru_cache(maxsize=None)
    def matching_value(powers):
        choices = [(0, 1)] + [(i+1, power) for i, power in enumerate(powers) if power]
        vector = [sum(power*vectors[i][j] for i, power in choices) for j in range(14)]
        pencil = [[sum(power*matrices[i][j][k] for i, power in choices) for k in range(14)]
                  for j in range(14)]
        return matching_polynomial_value(vector, pencil, shift)

    require(Fraction(2*DEGREE, SCALE) < Fraction(1, 16),
            "The interpolation grid must lie in the positive reference component")
    points = tuple(lattice(4, DEGREE))
    all_patterns = sorted({min(tuple(sorted(action[i] for i in axes)) for action in actions)
                           for axes in combinations(range(13),4)})
    counts = Counter()
    for axes in all_patterns:
        samples = {}
        for point in points:
            powers = [0]*13
            for i, coordinate in zip(axes, point):
                powers[i] = coordinate
            canonical = min(tuple(powers[i] for i in action) for action in actions)
            samples[point] = matching_value(canonical)
        if axes in CASES:
            for point,value in samples.items():
                coordinates = [Fraction(2*coordinate, SCALE) for coordinate in point]
                factor, mixed = factorization(axes, *coordinates)
                require(value == 4*SCALE**DEGREE*factor*mixed,
                        f"Incorrect factorization for {tuple(CONTACTS[i] for i in axes)}")
            counts["factorization"] += 1
            continue
        coeffs = ordinary_coefficients(samples)
        if min(coeffs.values()) >= 0 and coeffs[(0,)*4] > 0:
            counts["nonnegative coefficients"] += 1
            continue
        principal = [i for i,axis in enumerate(axes) if axis<3]
        require(len(principal)>1 and any(principal_certificate(coeffs, star,
                    tuple(i for i in principal if i!=star)) for star in principal),
                f"Missing certificate for {axes}")
        counts["principal substitution"] += 1

    for a, _, c, d in points:
        u = 1+a-a*c
        t0 = (a*a+a+1)*c+a+1
        ell = a*(a-1)*c*(c-1)+2*c+a*a+2*a+2
        endpoint = (1+c)*(-u)*principal_two_pairs(a,c,d) + t0*((1+c)*u+d*(ell-t0))
        require(endpoint == a*a*c*d*(a*c-a-c-1)**2, "Incorrect concave endpoint identity")
    require(counts == {"factorization": 14, "nonnegative coefficients": 29, "principal substitution": 8},
            "Incorrect classification of all four-axis orbits")
    print(f"Verified all {len(all_patterns)} four-axis orbits on {len(points)} exact grid points each.")
    print("29 direct coefficient tests, eight principal substitutions, and 14 factorizations.")


if __name__ == "__main__":
    verify()
