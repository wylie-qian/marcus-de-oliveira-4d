"""Verify the transformed determinant bounds for the two integer bases."""

from math import prod
from pathlib import Path
import json
import re

from BlockCone import PERMS, exceptional_value
from Certificate import check
from HoldenTriples import BLOCKS
from IsoclinicGlobal import dot, matrix_product
from IsoclinicGlobalClassical import determinant
from SpectralOrbitTen import BASIS, hessian


HERE = Path(__file__).resolve().parent


def directions():
    exceptional = [exceptional_value(PERMS[i], 1) for i in BASIS]
    ordinary = [[int({PERMS[i][j] for j in rows} == set(cols)) for i in BASIS]
                for rows, cols in BLOCKS]
    check(len(ordinary) == 13, "Incomplete list of ordinary blocks")
    return [exceptional, *ordinary]


def polar_mass(matrices, vectors):
    return sum(abs(dot(a, [dot(row, b) for row in matrix]))
               for matrix in matrices for a in vectors for b in vectors)


def kernel_columns():
    source = (HERE/"SpectralHeight.lean").read_text(encoding="utf-8")
    block = source.split("private def basisZ", 1)[1].split("!![", 1)[1].split("]", 1)[0]
    basis = [list(map(int, row.split(","))) for row in block.split(";")]
    check(len(basis) == 14 and all(len(row) == 14 for row in basis), "Incorrect height basis")
    return [row[4:13] for row in basis]


def determinant_bound(pair, family):
    left, right = pair
    size = len(family[0])
    for matrix in pair:
        check(len(matrix) == size and all(len(row) == size for row in matrix),
              "Incorrect row or column change")
        check(determinant(matrix) == 1, "A coordinate change must preserve the determinant")
    transformed = [matrix_product(matrix_product(left, matrix), right) for matrix in family]
    return prod(sum(abs(matrix[i][j]) for matrix in transformed for i in range(size))
                for j in range(size))


def factor_masses():
    source = (HERE/"SixSectionData.lean").read_text(encoding="utf-8")
    rows = re.findall(r"private def row\d+ : [^\n]*? := \[(.*?)\]\s*\n\n", source, re.S)
    coefficients = [[int(a) for a in re.findall(r"⟨(-?\d+), !\[", row)] for row in rows]
    check(len(rows) == 103 and sum(map(len, coefficients)) == 57691, "Incomplete sparse factor tables")
    return [sum(map(abs, row)) for row in coefficients]


def verify():
    data = json.loads((HERE/"CompactSectionBoundData.json").read_text(encoding="utf-8"))
    changes = data["transforms"]
    vectors = directions()
    pencils = [hessian(x) for x in vectors]
    J = hessian([1]*14)
    k, c = polar_mass([J], vectors), polar_mass(pencils, vectors)
    check((k,c) == (56,516), "Incorrect directional invariant mass")

    bounds = []
    for height, transform in zip((0,1,-1,2), changes[:4], strict=True):
        start = [[height*J[i][j]-pencils[0][i][j] for j in range(14)] for i in range(14)]
        bounds.append(determinant_bound(transform, [start, *pencils[1:]]))
    K = kernel_columns()
    Kt = list(zip(*K, strict=True))
    check(all(not any(row) for row in matrix_product(J, K)), "Incorrect compression columns")
    compression = [matrix_product(matrix_product(Kt, matrix), K) for matrix in pencils]
    bounds.append(determinant_bound(changes[4], compression))
    check(bounds == data["bounds"], "Incorrect transformed column products")

    d0,d1,dm,d2,comp = bounds
    numerator = (162*k*k*d0 + 9*c*k*(6*d1+2*dm+3*d0+d2)
                 + 9*c*c*(d1+dm+2*d0) + 6*c**3*comp)
    coefficient_bound = (numerator+5)//6
    check(coefficient_bound == data["coeff_bound"], "Incorrect eliminant coefficient bound")
    table_mass = max(factor_masses())
    check(table_mass <= 2**16, "A signed factor exceeds the prescribed mass")
    check(coefficient_bound+432*(2**16)**2 < 2**78, "The bases do not separate coefficients")
    print(f"Matching eliminant coefficient bound {coefficient_bound}.")
    print(f"All residuals fit two bases with product {2**78}.")


if __name__ == "__main__":
    verify()
