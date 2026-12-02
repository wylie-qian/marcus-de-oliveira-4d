"""Verify the degree-nine matching polynomial on all Holden two-axis slices."""

from fractions import Fraction
from itertools import combinations
from math import prod

from IsoclinicGlobal import BASIS, CONTACTS, PERMS, dot, parity, replacement, require
from IsoclinicGlobalClassical import (
    DEGREE, SCALE, certificate_data, determinant, lattice, matching_polynomial_value, quadratic,
)


def polynomial_numerator(first, second, x, y):
    """Return 128 times the stated polynomial restriction."""
    u, v, w = 2-x-y, 2-x+y, 2+x-y
    a, b = 2-x, 2+x
    match first, second:
        case "2143", "3412":
            return v*w*u**5*(u*u-4*x*y)
        case "2143", "1423":
            return v**3*w*u**5
        case ("2143", "3142") | ("2143", "2341"):
            return a**6*b*(a+2*y)**2
        case "2143", "4312":
            return a**5*(a+2*y)*(a*a*b+y*(6*x*x+8))
        case "1423", "3241":
            return v**3*w**3*u**3
        case "1423", "3142":
            return a**6*b*(b+2*y)**2
        case "1423", "2413":
            return a**4*b**3*(a+2*y)**2
        case ("3142", "2413") | ("3142", "4312"):
            return 512*(1+x)**2*(1+y)**2
        case _:
            raise ValueError("Unexpected pair of contact directions")


def pair_orbits(actions):
    pending = set(combinations(range(len(CONTACTS)), 2))
    while pending:
        i, j = min(pending)
        orbit = {tuple(sorted((action[i], action[j]))) for action in actions}
        require(orbit <= pending, "Pair orbits must be disjoint")
        pending.difference_update(orbit)
        yield i, j


def verify_restrictions(directions, pencils, shift, actions):
    require(DEGREE == 9 and Fraction(2*DEGREE, SCALE) < Fraction(1, 16),
            "The grid must remain in the positive reference component")
    pairs = tuple(pair_orbits(actions))
    require(len(pairs) == 10, "Expected ten orbits of the 78 pairs")
    samples = tuple(lattice(2, DEGREE))
    for i, j in pairs:
        for m, n in samples:
            vector = [a + m*b + n*c for a, b, c in
                      zip(directions[0], directions[i+1], directions[j+1])]
            pencil = [[a + m*b + n*c for a, b, c in zip(r, s, t)] for r, s, t in
                      zip(pencils[0], pencils[i+1], pencils[j+1])]
            value = matching_polynomial_value(vector, pencil, shift)
            numerator = polynomial_numerator(CONTACTS[i], CONTACTS[j],
                                             Fraction(2*m, SCALE), Fraction(2*n, SCALE))
            require(128*value == SCALE**DEGREE*numerator, "Incorrect polynomial restriction")
    print(f"Verified {len(samples)*len(pairs)} exact samples for the ten two-axis orbits.")


def verify_boundary(indices, directions, pencils, shift):
    matrix = ((8, -3, 3, 3), (-3, 0, -1, 9), (3, 9, 0, 1), (-3, 1, 9, 0))
    require(all(dot(a, b) == 91*int(i == j) for i, a in enumerate(matrix)
                for j, b in enumerate(matrix)), "Incorrect orthogonal normalization")
    weights = [parity(p)*prod(matrix[i][p[i]] for i in range(4)) for p in PERMS]
    require(sum(weights) == 91**2, "Expected a proper rotation")
    costs = [replacement(weights)[i] for i in indices]
    require(costs == [-4, 85, 85, 85, 5828, 4, 4, 4, 1, 729, 1, 729, 1, 729],
            "Incorrect replacement weights")
    axis = 1+CONTACTS.index("3241")
    endpoint = Fraction(-2*costs[0], costs[axis])
    require(endpoint == 2, "Incorrect axis endpoint")
    g = [2*int(p[1] == 1) for p in PERMS]
    vector = [Fraction(x, SCALE)+y for x, y in zip(directions[0], directions[axis])]
    pencil = [[Fraction(x, SCALE)+y for x, y in zip(r, s)]
              for r, s in zip(pencils[0], pencils[axis])]
    require(vector == [g[i] for i in BASIS] and dot(weights, g) == 0,
            "The endpoint must be a single-assignment gap with zero mean")
    require(quadratic(shift, vector) == quadratic(pencil, vector) == 0,
            "The endpoint must have K=C=0")
    require(polynomial_numerator("1423", "3241", 0, endpoint) == 0,
            "The endpoint must have Q=0")
    print("Verified the vanishing pure-axis Bernstein coefficient of an SO(4) rotation.")


def verify_nonzero_spectral_quadratic():
    # The canonical chart, with c=(0,1,i,2), alpha=1 and beta=i.
    c = ((0, 0), (1, 0), (0, 1), (2, 0))
    squared = [[x*x+y*y for x, y in c], [(1+x)**2+y*y for x, y in c],
               [(1-y)**2+x*x for x, y in c], [1]*4]
    require(determinant(squared) == 8, "The spectral quadratic must be nonzero on this chart")


def verify():
    indices, directions, pencils, shift, actions = certificate_data()
    verify_nonzero_spectral_quadratic()
    verify_restrictions(directions, pencils, shift, actions)
    verify_boundary(indices, directions, pencils, shift)


if __name__ == "__main__":
    verify()
