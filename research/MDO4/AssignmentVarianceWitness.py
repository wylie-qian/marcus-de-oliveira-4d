"""Check the assignment variance of both relaxed weight examples by exact arithmetic."""
from fractions import Fraction
from functools import reduce
from itertools import permutations, product
from math import gcd, lcm
from pathlib import Path

from IsoclinicGlobal import require
from RelaxedWitness import NUMERATORS, WEIGHT_DENOMINATOR


PERMS = tuple(permutations(range(4)))
CELLS = tuple(product(range(4), repeat=2))


def covariance(numerators, denominator):
    require(sum(numerators) == denominator, "The weights must sum to one")
    columns = [[int(p[i] == a) for p in PERMS] for i,a in CELLS]
    means = [sum(w*v for w,v in zip(numerators,col)) for col in columns]
    return [[denominator*sum(w*v*u for w,v,u in zip(numerators,x,y)) - means[i]*means[j]
             for j,y in enumerate(columns)] for i,x in enumerate(columns)]


def gram_certificate():
    original = covariance(NUMERATORS,WEIGHT_DENOMINATOR)
    residual = [[Fraction(v) for v in row] for row in original]
    factors = []
    for i,a in product(range(3),repeat=2):
        k = 4*i+a
        pivot = residual[k][k]
        require(pivot > 0, "Nonpositive covariance pivot")
        column = [row[k] for row in residual]
        den = lcm(*(v.denominator for v in column))
        ints = [int(den*v) for v in column]
        divisor = reduce(gcd,ints)
        primitive = [v//divisor for v in ints]
        factor = Fraction(divisor,den)**2/pivot
        factors.append((factor,primitive))
        residual = [[residual[i][j] - factor*primitive[i]*primitive[j] for j in range(16)]
                    for i in range(16)]
    require(all(v == 0 for row in residual for v in row), "The rank-nine Gram factorization is incomplete")
    scale = lcm(*(q.denominator for q,_ in factors))
    weights = [int(scale*q) for q,_ in factors]
    vecs = [v for _,v in factors]
    require(all(w > 0 for w in weights), "All nine squares need positive multipliers")
    require(all(scale*original[i][j] == sum(w*v[i]*v[j] for w,v in zip(weights,vecs))
                for i,j in product(range(16),repeat=2)), "An integer Gram entry differs")
    return scale,weights,vecs


def first_witness():
    table = {"1342":1, "1423":1, "3214":1, "4132":1, "1432":-1}
    law = [Fraction(table.get("".join(str(i+1) for i in p),0),3) for p in PERMS]
    t = [int(p[1] == 3) + int(p[2] == 2) for p in PERMS]
    mean = sum(w*x for w,x in zip(law,t))
    variance = sum(w*x*x for w,x in zip(law,t)) - mean*mean
    require(mean == 0 and variance == Fraction(-2,3), "Unexpected variance of the PR example")
    return variance


def lean_data(scale, weights, vecs):
    def array(items):
        return "![" + ",".join(map(str,items)) + "]"
    slices = [array(array(v[k:k+4]) for k in range(0,16,4)) for v in vecs]
    return (f"private def scale : ℤ := {scale}\n\n"
            f"private def mult : Fin 9 → ℤ := {array(weights)}\n\n"
            "private def factor : Fin 9 → Fin 4 → Fin 4 → ℤ := ![\n  " + ",\n  ".join(slices) + "]")


if __name__ == "__main__":
    scale,weights,vecs = gram_certificate()
    source = Path(__file__).with_name("AssignmentVarianceWitness.lean").read_text(encoding="utf8")
    require(lean_data(scale,weights,vecs) in source, "The kernel certificate differs from the reconstructed factors")
    print(f"PR #44345 assignment variance {first_witness()}. "
          f"The all-orders relaxed law has a rank-nine positive Gram certificate. "
          f"All 256 covariance entries agree with the sum of {len(weights)} squares at scale {scale}.")
