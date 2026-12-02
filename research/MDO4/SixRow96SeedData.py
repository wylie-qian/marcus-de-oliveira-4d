"""Generate the integral congruence at the scale-14 reference of section 96."""

import argparse
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path

from FiveChamberData import lean_vector
from IsoclinicGlobal import require
from SixChamberData import header, load_inputs
from SpectralOrbitTen import hessian


def bilinear(matrix, left, right):
    return sum(u*a*v for u,row in zip(left,matrix,strict=True) for a,v in zip(row,right,strict=True))


def integral(v):
    denominator = lcm(*(x.denominator for x in v))
    entries = [int(x*denominator) for x in v]
    divisor = gcd(*entries)
    return [x//divisor for x in entries]


def diagonalize(matrix):
    n = len(matrix)
    basis = [[int(i == j) for i in range(n)] for j in range(n)]
    columns, diagonal = [], []
    while basis:
        pivot = next((i for i, v in enumerate(basis) if bilinear(matrix,v,v)), None)
        require(pivot is not None, "Expected an available symmetric pivot")
        direction = basis.pop(pivot)
        value = bilinear(matrix,direction,direction)
        columns.append(direction)
        diagonal.append(value)
        for i,v in enumerate(basis):
            ratio = Fraction(bilinear(matrix,v,direction),value)
            basis[i] = integral([x-ratio*y for x,y in zip(v,direction,strict=True)])
    require(all(bilinear(matrix,u,v)==(diagonal[i] if i==j else 0)
                for i,u in enumerate(columns) for j,v in enumerate(columns)), "The congruence does not reconstruct")
    return tuple(zip(*columns,strict=True)), diagonal


def render():
    # Twice the canonical basis gap at (1/2,1/2,1/2,14,14,14).
    vector = (7,32,3,59,1,3,0,0,28,28,2,0,0,0)
    one = (1,)*len(vector)
    K = bilinear(hessian(one),vector,vector)
    C = bilinear(hessian(vector),vector,vector)
    matrix = hessian([C-3*K*x for x in vector])
    congruence, diagonal = diagonalize(matrix)
    require(sum(x<0 for x in diagonal)==5, "The seed has the wrong inertia")
    q = load_inputs()[0][6][96][1]
    coefficients = [sum(Fraction(c,2**sum(e[:3])) for e,c in q.items() if sum(e[3:])==j) for j in range(6)]
    require(all(x>0 for x in coefficients[:-1]) and coefficients[-1]<0 and
            sum(c*14**j for j,c in enumerate(coefficients))<0, "The tail seed must follow the unique positive root")
    values = [str(c.numerator) if c.denominator==1 else f"({c.numerator}/{c.denominator})" for c in coefficients]
    lines = header("SixRow96SeedData", ["SixRow96Radial"],
                   "Integral diagonalization and rational radial coefficients at the tail reference.",
                   source="SixRow96SeedData.py")
    lines.extend(["open scoped Matrix", "",
                  f"def doubledGap : Fin 14 → ℤ := {lean_vector(vector)}", "",
                  f"def quadraticValue : ℤ := {K}", "", f"def cubicValue : ℤ := {C}", "",
                  "def congruence : Matrix (Fin 14) (Fin 14) ℤ := ![\n  " +
                  ",\n  ".join(lean_vector(row) for row in congruence) + "]", "",
                  f"def signedDiagonal : Fin 14 → ℤ := {lean_vector(diagonal)}", "",
                  f"def referenceCoefficients : Fin 6 → ℚ := {lean_vector(values)}", "",
                  "end OMA.MDO4.SixRow96SeedData", ""])
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    args.destination.write_text(render(),encoding="utf8",newline="\n")
