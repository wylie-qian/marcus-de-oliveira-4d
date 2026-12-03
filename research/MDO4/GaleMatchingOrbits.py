"""Represent the degree-nine matching polynomial by its 231 permutation orbits."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import comb
from pathlib import Path
import json

from GaleMatchingPolynomial import fourier_basis, signed_polynomial
from IsoclinicGlobal import parity, require


# Each pair (a,b) represents a+b*w, with w^2+w+1=0.
UNITS = ((1, 0), (0, 1), (-1, -1))
S3 = tuple(permutations(range(3)))
TRIPLES = tuple(tuple(p for p in S3 if parity(p) == s) for s in (1, -1))


def multiply(a, b):
    x, y = a
    z, t = b
    return x*z-y*t, x*t+y*z-y*t


def scale(a, n):
    return n*a[0], n*a[1]


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


@lru_cache(None)
def two_modes(p, q):
    """Coefficients of (u+v)^p (w u+w² v)^q in the two cyclic Fourier modes."""
    terms = {}
    for i in range(p+1):
        for j in range(q+1):
            power = i+j
            term = scale(UNITS[(2*q-j) % 3], comb(p, i)*comb(q, j))
            terms[power] = add(terms.get(power, (0, 0)), term)
    return [(n, p+q-n, a) for n, a in terms.items() if a != (0, 0)]


def eisenstein_coefficients(q):
    result = {}
    for exponents, coefficient in q.terms():
        a, b, c, d, *others = map(int, exponents)
        for p, m, u in two_modes(a, b):
            for r, s, v in two_modes(c, d):
                key = (p, m, r, s, *others)
                term = scale(multiply(u, v), int(coefficient))
                result[key] = add(result.get(key, (0, 0)), term)
    return {key: v for key, v in result.items() if v != (0, 0)}


def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


def action(r, c, transpose):
    """A row and column relabeling, optionally preceded by transposition."""
    def move(p):
        a = inverse(p) if transpose else p
        return tuple(c[a[i]] for i in inverse(r))
    positions, phases = [], []
    for triple in TRIPLES:
        images = list(map(move, triple))
        dest = int(parity(images[0]) < 0)
        ids = [TRIPLES[dest].index(p) for p in images]
        step = (ids[1]-ids[0]) % 3
        require(step in (1, 2) and ids[2] == (ids[0]+2*step) % 3, "Invalid cyclic action")
        swap = int(step == 2)
        positions.extend((2*dest+swap, 2*dest+1-swap))
        phases.extend((step*ids[0], -step*ids[0]))
    for i, j in product(range(3), repeat=2):
        row, col = (j, i) if transpose else (i, j)
        positions.append(4+3*r[row]+c[col])
        phases.append(0)
    return tuple(positions), tuple(phases), parity(r)*parity(c)


def transport(exponents, coeff, symmetry):
    positions, phases, sign = symmetry
    out = [0]*len(positions)
    for i, dest in enumerate(positions):
        out[dest] = exponents[i]
    phase = sum(a*b for a, b in zip(exponents, phases)) % 3
    return tuple(out), scale(multiply(coeff, UNITS[phase]), sign)


def verify(write=None):
    q, _ = signed_polynomial(fourier_basis())
    target = eisenstein_coefficients(q)
    actions = [action(r, c, t) for r, c, t in product(S3, S3, (False, True))]
    rebuilt, reps = {}, []
    for exp, coef in sorted(target.items()):
        if exp in rebuilt:
            continue
        orbit = {}
        for symmetry in actions:
            moved, transformed = transport(exp, coef, symmetry)
            require(orbit.setdefault(moved, transformed) == transformed, "Inconsistent stabilizer")
        require(not rebuilt.keys() & orbit.keys(), "Overlapping representative orbits")
        rebuilt.update(orbit)
        reps.append((exp, coef, len(orbit)))
    require(rebuilt == target, "The representatives do not reconstruct the polynomial")
    require(len(reps) == 231 and len(rebuilt) == 10924, "Unexpected Fourier support")
    data = json.dumps(reps, separators=(',', ':')).encode('ascii')
    if write:
        write.write_bytes(data)
    print(f"231 orbits reconstruct 10,924 monomials from {len(data):,} bytes of JSON.")
    print("Orbit sizes and multiplicities", dict(sorted(Counter(n for _, _, n in reps).items())))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", type=Path, help="write the checked representative list as ASCII JSON")
    verify(parser.parse_args().write)
