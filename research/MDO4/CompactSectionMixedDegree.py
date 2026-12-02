"""Check the small integral data for the degree-four argument."""

from collections import Counter
from math import prod
from pathlib import Path
import re

from BlockCone import PERMS
from Certificate import check
from HoldenTriples import BLOCKS
from IsoclinicGlobal import inverse
from SpectralOrbitTen import BASIS, hessian


def integral_inverse(matrix):
    result = inverse([list(row) for row in matrix])
    check(all(x.denominator == 1 for row in result for x in row),
          "The coordinate change must have an integral inverse")
    return [tuple(map(int, row)) for row in result]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def mul(A, v):
    return [dot(row, v) for row in A]


PIVOTS = (
    (0, 2, 3, 12), (0, 6, 8, 13), (6, 9, 11, 12),
    (0, 5, 7, 10), (0, 5, 7, 10), (0, 1, 3, 4), (0, 1, 3, 4),
    (1, 2, 5, 9), (2, 3, 10, 11), (0, 5, 6, 10), (0, 1, 3, 4),
    (0, 1, 10, 13), (0, 3, 5, 8),
)


def degree_bound(axis):
    return 6 if 3 <= axis <= 6 else 4


def check_axis(axis, u, J):
    B = hessian(u)
    Ju = mul(J, u)
    check(not any(mul(B, u)) and dot(u, Ju) == 0, "The axis quadrics must vanish")
    check(bool(any(Ju)) == (degree_bound(axis) == 4), "The quadratic slope class is wrong")
    if not any(Ju):
        return

    pivots = PIVOTS[axis]
    free = [j for j in range(14) if j not in pivots]
    W = integral_inverse([[B[i][j] for j in pivots] for i in pivots])
    selected = next(j for j in free if u[j] == 1)
    columns = [[int(i == j) for i in range(14)] for j in pivots]
    for j in free:
        if j == selected:
            continue
        kernel_vector = [int(i == j) for i in range(14)]
        for i, x in zip(pivots, mul(W, [B[k][j] for k in pivots]), strict=True):
            kernel_vector[i] = -x
        columns.append(kernel_vector)
    columns.append(u)
    V = list(zip(*columns, strict=True))
    integral_inverse(V)
    check(all(not any(mul(B, col)) for col in columns[4:]),
          "The first four coordinates must support the axis Hessian")


def check_sections(source):
    contents = source.read_text(encoding="utf-8")
    axis_data = contents.split("private def axisOrder", 1)[1].split("private theorem", 1)[0]
    axis_vectors = [tuple(map(int, vector.split(",")))
                    for vector in re.findall(r"!\[([\d, ]+)\]", axis_data)]
    rows = re.findall(r"private def row\d+ : [^\n]*? := \[(.*?)\]\s*\n\n", contents, re.S)
    check(len(rows) == len(axis_vectors) == 103, "Incomplete six-axis table")
    counts = Counter()
    terms = 0
    for axes, table in zip(axis_vectors, rows, strict=True):
        check(len(axes) == 6 and all(0 <= a < 13 for a in axes), "Invalid six-axis labels")
        caps = [degree_bound(axis) for axis in axes]
        powers = [tuple(map(int, e.split(",")))
                  for e in re.findall(r"⟨-?\d+, !\[([\d ,]+)\]⟩", table)]
        check(powers and all(all(2*i <= cap for i, cap in zip(p, caps, strict=True))
                             for p in powers), "A signed factor falls outside the box")
        terms += len(powers)
        counts[prod(cap+1 for cap in caps[:-1])] += 1
    check(terms == 57691, "Incomplete signed coefficient table")
    return dict(sorted(counts.items()))


def verify(source):
    J = hessian([1]*14)
    check(not any(mul(J, [1]*14)), "The constant matching coordinate must be in the kernel")
    check(len(BLOCKS) == 13, "Incomplete ordinary direction table")
    for axis, (rows, cols) in enumerate(BLOCKS):
        u = [int({PERMS[i][j] for j in rows} == set(cols)) for i in BASIS]
        check_axis(axis, u, J)
    print("Verified the ordinary directions and the 103 mixed-radix boxes.")
    print("Largest positional stride and frequency:", check_sections(source))


if __name__ == "__main__":
    verify(Path(__file__).with_name("SixSectionData.lean"))
