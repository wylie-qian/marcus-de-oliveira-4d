"""Recover every four-, five- and six-variable sparse table from one integer determinant per row."""

from hashlib import sha256
from pathlib import Path
import re

from flint import fmpz, fmpz_mat

from EliminantSections import normalized_directions
from IsoclinicGlobal import require
from IsoclinicGlobalClassical import certificate_data, quadratic


HERE = Path(__file__).resolve().parent


def recorded(size_name):
    text = (HERE/(size_name+"SectionData.lean")).read_text(encoding="utf-8")
    prefix = text.split("private def axisOrder", 1)[1].split("private theorem", 1)[0]
    axes = [tuple(map(int, row.split(","))) for row in re.findall(r"!\[([\d, ]+)\]", prefix)]
    polys = re.findall(r"private def row\d+ : [^\n]*? := \[(.*?)\]\s*\n\n", text, re.S)
    require(len(axes) == len(polys), "The axis and table lists differ in length")
    for a, table in zip(axes, polys):
        yield a, [(tuple(map(int, e.split(","))), int(c))
                  for c, e in re.findall(r"⟨(-?\d+), !\[([\d ,]+)\]⟩", table)]


def signed_value(axes, vectors, pencils, shift):
    n = len(axes)
    point = [fmpz(1) << (8*4**(n-1-i)) for i in range(n)]
    weights = [(0, 1)]+[(a+1, x) for a, x in zip(axes, point)]
    g = [sum(x*vectors[a][i] for a, x in weights) for i in range(14)]
    hessian = [[sum(x*pencils[a][i][j] for a, x in weights) for j in range(14)] for i in range(14)]
    quadratic_gap, cubic_gap = quadratic(shift, g), quadratic(hessian, g)
    require(quadratic_gap != 0, "The matching quadratic vanishes at the encoding point")
    matrix = fmpz_mat([[cubic_gap*shift[i][j]-3*quadratic_gap*hessian[i][j]
                        for j in range(14)] for i in range(14)])
    discriminant = -matrix.det()
    root = discriminant.isqrt()
    magnitude, remainder = divmod(root, 4*3**7*quadratic_gap**6)
    require(not remainder and root**2 == discriminant, "The Hessian determinant square is inexact")
    signed = magnitude if magnitude % 256 == 1 else -magnitude
    require(signed % 256 == 1, "The constant coefficient must be one")
    return signed


def decode(n, signed):
    terms = []
    for address in range(4**n):
        if signed == 0:
            break
        coefficient = (int(signed % 256)+128) % 256-128
        signed = (signed-coefficient)//256
        if coefficient:
            e = tuple((address >> (2*(n-1-i))) % 4 for i in range(n))
            terms.append((e, coefficient))
    require(not signed, "The recovered integer extends beyond the degree box")
    return terms


if __name__ == "__main__":
    data = certificate_data()
    _, vectors, pencils = normalized_directions(data)
    digest = sha256()
    for label, expected_rows, expected_terms in (("Four", 40, 3197), ("Five", 73, 15621), ("Six", 103, 57691)):
        count = length = 0
        for j, (axes, original) in enumerate(recorded(label)):
            terms = decode(len(axes), signed_value(axes, vectors, pencils, data[3]))
            require(terms == original, f"{label}-axis row {j} has a different coefficient table")
            digest.update(repr((axes, terms)).encode())
            count += 1
            length += len(terms)
        require((count, length) == (expected_rows, expected_terms), "Incomplete table set")
        print(f"{label}-axis tables recovered: {count} rows, {length} signed coefficients.")
    print("SHA-256", digest.hexdigest())
