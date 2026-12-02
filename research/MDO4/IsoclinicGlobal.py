"""Exact arithmetic for the spectrum-uniform support bound in IsoclinicGlobal.md."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import prod

from BlockCone import exceptional_value, row_reduce
from FacetCertificate import LABELS, PERMS, dot


DOUBLE = ("2143", "3412", "4321")
POSITIVE_CYCLES = ("1423", "3241", "4132", "2314")
FOUR_CYCLES = ("3142", "2413", "4312", "3421", "2341", "4123")
CONTACTS = DOUBLE + POSITIVE_CYCLES + FOUR_CYCLES
BASIS = (0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 16, 18)
DENOMINATOR = 14209
Q0, Q1 = 4609, 7760


def require(ok, message):
    if not ok:
        raise ValueError(message)


def parity(p):
    return (-1) ** sum(a > b for i, a in enumerate(p) for b in p[i+1:])


def matchings(indices):
    if not indices:
        yield ()
        return
    i, *rest = indices
    for j in rest:
        for tail in matchings([k for k in rest if k != j]):
            yield ((i, j),) + tail


def bracket_terms(matching):
    return {
        sum(1 << edge[bit] for edge, bit in zip(matching, bits)): (-1) ** sum(bits)
        for bits in product(range(2), repeat=4)
    }


def square_terms(matching):
    for choices in product(range(3), repeat=4):
        exponent = sum(k*3**i + (2-k)*3**j for k, (i, j) in zip(choices, matching))
        coefficient = (-2) ** choices.count(1)
        yield exponent, coefficient


def matrix_product(a, b):
    columns = tuple(zip(*b))
    return [[dot(r, c) for c in columns] for r in a]


def inverse(matrix):
    n = len(matrix)
    reduced, pivots = row_reduce([row + [int(i == j) for j in range(n)] for i, row in enumerate(matrix)])
    require(pivots == list(range(n)), "Expected an invertible matrix")
    return [row[n:] for row in reduced]


def infinity_norm(matrix):
    return max(sum(map(abs, row)) for row in matrix)


def bracket_coordinates():
    all_matchings = tuple(matchings(tuple(range(8))))
    bipartite = tuple(tuple((i, 4+p[i]) for i in LABELS) for p in PERMS)
    monomials = tuple(sum(1 << i for i in I) for I in combinations(range(8), 4))
    index = {m: i for i, m in enumerate(all_matchings)}

    def expansion(m):
        terms = bracket_terms(m)
        return [terms.get(k, 0) for k in monomials]

    basis = [expansion(bipartite[i]) for i in BASIS]
    _, columns = row_reduce(basis)
    require(len(columns) == 14, "Expected fourteen independent bracket coordinates")
    inv = inverse([[row[j] for j in columns] for row in basis])
    rows = [expansion(m) for m in all_matchings]
    linear = matrix_product([[r[j] for j in columns] for r in rows], inv)
    require(matrix_product(linear, basis) == rows, "A matching lacks a bracket expansion")
    require(all(x.denominator == 1 for row in linear for x in row), "Expected integer bracket coordinates")
    linear = [list(map(int, row)) for row in linear]
    observations = [linear[index[m]] for m in bipartite]
    signs = [parity(tuple(x for edge in m for x in edge)) for m in all_matchings]
    return all_matchings, signs, linear, observations


def verify_gradient(matchings, signs, linear):
    gradients = [Counter() for _ in BASIS]
    for matching, sign, row in zip(matchings, signs, linear):
        for exponent, coeff in square_terms(matching):
            for gradient, z in zip(gradients, row):
                if z:
                    gradient[exponent] += sign * coeff * z
    require(all(not any(g.values()) for g in gradients), "A cubic gradient has a nonzero coefficient")


def verify_separation(matchings, signs, linear, obs):
    verify_gradient(matchings, signs, linear)
    names = tuple("".join(str(i+1) for i in p) for p in PERMS)
    basis = [obs[names.index(s)] for s in ("1234", *CONTACTS)]
    coordinates = inverse(basis)
    variations = [row[1:] for row in coordinates]
    ones = [1]*14
    e = [exceptional_value(p, 1) for p in PERMS]
    e_coords = [e[i] for i in BASIS]
    require([dot(r, e_coords) for r in obs] == e, "Incorrect exceptional ray")
    require(all(z >= 0 for z in e), "A permutation has negative exceptional height")
    require([e[names.index(s)] for s in ("1234", *CONTACTS)] == [2] + [0]*13,
            "Incorrect zero locus for the exceptional ray")
    require([dot(r, ones) for r in obs] == [1]*24, "Incorrect constant vector")
    obs_sign = tuple(parity(p) for p in PERMS)
    bipartite = tuple(all(i < 4 <= j for i, j in m) for m in matchings)
    require([dot(r, ones) for r in linear] == list(map(int, bipartite)), "Incorrect constant shifts")
    require([sign for sign, ok in zip(signs, bipartite) if ok] == list(obs_sign),
            "Incorrect bipartite matching signs")
    require(sum(obs_sign) == 0 and all(dot(obs_sign, col) == 0 for col in zip(*obs)),
            "Incorrect alternating sum")

    def hessian(root_values):
        return [[sum(sign*v*row[i]*row[j] for sign, v, row in zip(signs, root_values, linear))
                 for j in range(14)] for i in range(14)]

    h0 = [1-x for x in e_coords]
    base = [dot(r, h0) for r in linear]
    require(sum(sign*z**3 for sign, z in zip(signs, base)) == 0, "The base cubic must vanish")
    inv_hessian = inverse(hessian(base))
    hscale = infinity_norm(matrix_product(inv_hessian, hessian(list(map(int, bipartite)))))
    diff = tuple(zip(*matrix_product(linear, variations)))
    hvar = max(infinity_norm(matrix_product(inv_hessian, hessian(q))) for q in diff)
    require(hscale <= 8 and hvar <= Fraction(21, 2), "Incorrect Hessian perturbation bounds")

    e_vars = tuple(zip(*matrix_product(obs, variations)))
    require(sum(sign*z*z for sign, z in zip(obs_sign, e)) == 2, "Incorrect base alternating square")
    k1 = max(abs(2*sum(sign*z*t for sign, z, t in zip(obs_sign, e, u))) for u in e_vars)
    k2 = max(abs(sum(sign*a*b for sign, a, b in zip(obs_sign, u, v)))
             for u,v in combinations_with_replacement(e_vars, 2))
    require(k1 <= 2 and k2 <= Fraction(3,2), "Incorrect alternating square bounds")
    c1 = max(abs(3*sum(sign*z*z*t for sign, z, t in zip(signs, base, u))) for u in diff)
    c2 = max(abs(3*sum(sign*z*a*b for sign,z,a,b in zip(signs, base, u, v)))
             for u,v in combinations_with_replacement(diff, 2))
    c3 = max(abs(sum(sign*a*b*c for sign,a,b,c in zip(signs, u, v, w)))
             for u,v,w in combinations_with_replacement(diff, 3))
    require(c1 <= 3 and c2 <= 3 and c3 <= Fraction(3,2), "Incorrect shifted cubic bounds")
    s = Fraction(1, 16)
    lower_k = 2 - 2*s - Fraction(3, 2)*s**2
    upper_c = 3*s + 3*s**2 + Fraction(3, 2)*s**3
    require(lower_k > 0 and 8*upper_c/(3*lower_k) + Fraction(21,2)*s < 1,
            "The Hessian separation estimate must be strict")
    print("Verified the cubic gradient and the rational Hessian certificate for the 13-gap bound.")


def masses(weights, rows, cols):
    return sum(w for w, p in zip(weights, PERMS) if {p[i] for i in rows} == set(cols))


def replacement(weights):
    def q(I, J):
        return masses(weights, I, J)

    diag = [q((i,), (i,)) for i in LABELS]
    t = Fraction(-sum(diag) - q((0,1),(0,2)) - q((0,1),(1,3)) +
                 q((0,2),(0,1)) + q((0,2),(2,3)), 4)
    out = {"1234": -t}
    out.update(zip(DOUBLE, (q((0,j),(0,j)) + t for j in (1,2,3))))
    out.update(zip(POSITIVE_CYCLES, (d+t for d in diag)))
    low_pairs = (((0,1),(0,2)), ((0,1),(1,3)), ((0,2),(0,3)),
                 ((0,2),(1,2)), ((0,3),(0,1)), ((0,3),(2,3)))
    out.update(zip(FOUR_CYCLES, (q(I,J) for I,J in low_pairs)))
    return [out.get("".join(str(i+1) for i in p),0) for p in PERMS]


def verify_rotation():
    blocks = tuple((I,J) for k in range(5)
                   for I,J in product(combinations(LABELS,k), repeat=2))
    for j in range(24):
        basis = [int(i == j) for i in range(24)]
        w = replacement(basis)
        require(all(masses(basis,I,J) == masses(w,I,J) for I,J in blocks),
                "A block marginal of the signed replacement differs")
    signs = ((1,1,1,1),(-1,1,-1,1),(-1,1,1,-1),(-1,-1,1,1))
    degree = tuple(sum(i != p[i] for i in LABELS) for p in PERMS)
    monomial_sign = tuple(parity(p)*prod(signs[i][p[i]] for i in LABELS) for p in PERMS)
    # Coefficients in order of increasing b degree in a^4, a^3*b, ..., b^4.
    expected = {"1234": (1,0,3,-2,0)}
    expected.update(dict.fromkeys(DOUBLE, (0,0,-1,2,1)))
    expected.update(dict.fromkeys(POSITIVE_CYCLES, (0,0,0,2,0)))
    expected.update(dict.fromkeys(FOUR_CYCLES, (0,0,1,-2,1)))
    names = tuple("".join(str(i+1) for i in p) for p in PERMS)
    for power in range(5):
        w = [s*int(k==power) for s,k in zip(monomial_sign,degree)]
        require(replacement(w) == [expected.get(s,(0,)*5)[power] for s in names],
                "Incorrect quartic for the equal-three quaternion family")
    a, b, d = Q0, Q1, DENOMINATOR
    matrix = ((a,b,b,b),(-b,a,-b,b),(-b,b,a,-b),(-b,-b,b,a))
    require(all(dot(row, col) == d*d*int(i==j)
                for i, row in enumerate(matrix) for j, col in enumerate(matrix)),
            "The quaternion matrix must be orthogonal after normalization")
    w = [parity(p)*prod(matrix[i][p[i]] for i in LABELS) for p in PERMS]
    require(sum(w) == d**4, "Incorrect determinant normalization")
    r = replacement(w)
    tau = -r[0]
    positive = [z for z in r if z>0]
    require(tau > 0 and len(positive) == 13 and min(positive) > 32*tau,
            "The example must be obstructed and have strictly sufficient positive weights")
    require(sum(z*exceptional_value(p,1) for z,p in zip(r,PERMS)) == -2*tau,
            "Incorrect strict separation from all common block laws")
    print(f"Verified q = ({a}, {b}, {b}, {b})/{d}, obstruction {Fraction(tau,d**4)}.")


def verify():
    verify_separation(*bracket_coordinates())
    verify_rotation()


if __name__ == "__main__":
    verify()
