"""Exact certificates for fixed-order relaxations of MDO4 H2.

Run with Python 3.9 or later. Only the standard library is needed.
The row order is (i, j, l, k) = (1, 2, 3, 4), and the weights below
are abstract signed weights on one-line permutations.
"""

from fractions import Fraction
from itertools import combinations, permutations
from math import prod


ROWS = (1, 2, 3, 4)
PERMUTATIONS = tuple(permutations(ROWS))


def check(condition, message):
    if not condition:
        raise ValueError(message)


def gaussian_product(left, right):
    a, b = left
    c, d = right
    return a * c - b * d, a * d + b * c


def vertex(nodes, permutation):
    a, (b_re, b_im), d = (nodes[column - 1] for column in permutation[:3])
    p = gaussian_product(a, (1 + b_re, b_im))
    return (*p, *gaussian_product(p, d))


def blocks(weights):
    sums = {}
    for size in range(5):
        subsets = tuple(combinations(ROWS, size))
        for row_set in subsets:
            for column_set in subsets:
                sums[row_set, column_set] = sum(
                    weight
                    for permutation, weight in weights.items()
                    if tuple(sorted(permutation[row - 1] for row in row_set)) == column_set
                )
    return sums


def affine_dimension(points):
    base, *others = points
    rows = [[Fraction(x - y) for x, y in zip(point, base)] for point in others]
    rank = 0
    for column in range(len(base)):
        pivot = next((index for index in range(rank, len(rows)) if rows[index][column]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for row in rows[rank + 1 :]:
            factor = row[column] / rows[rank][column]
            for index in range(column, len(base)):
                row[index] -= factor * rows[rank][index]
        rank += 1
    return rank


def term_slacks(weights, block_sums):
    return {
        permutation: prod(
            block_sums[(row,), (column,)]
            for row, column in zip(ROWS, permutation)
        ) - weights.get(permutation, 0) ** 2
        for permutation in PERMUTATIONS
    }


def check_violation(nodes, normal, weights, expected_maximum, expected_mean):
    check(set(weights).issubset(PERMUTATIONS), "invalid permutation")
    block_sums = blocks(weights)
    check(len(block_sums) == 70, "incorrect number of blocks")
    check(all(value >= 0 for value in block_sums.values()), "negative block sum")
    check(block_sums[(), ()] == 1, "incorrect total mass")

    vertices = {permutation: vertex(nodes, permutation) for permutation in PERMUTATIONS}
    heights = {
        permutation: sum(coefficient * coordinate for coefficient, coordinate in zip(normal, point))
        for permutation, point in vertices.items()
    }
    maximum = max(heights.values())
    mean = sum(weights.get(permutation, 0) * heights[permutation] for permutation in PERMUTATIONS)
    check(maximum == expected_maximum and mean == expected_mean and mean > maximum,
          "incorrect height or signed mean")
    check(any(normal[2:]), "the functional vanishes on the Q coordinates")
    check(any(weight < 0 and heights[permutation] < maximum for permutation, weight in weights.items()),
          "no negative weight strictly below the supporting plane")

    maximizers = tuple(permutation for permutation in PERMUTATIONS if heights[permutation] == maximum)
    face = [vertices[permutation] for permutation in maximizers]
    # The face differences span the kernel of the normal within the full
    # affine span. Any real linear functional constant on the face is
    # therefore proportional to the normal on the full span of differences.
    check(affine_dimension(face) == affine_dimension(vertices.values()) - 1,
          "the maximizing face is not a relative facet")
    return block_sums, maximizers


def verify_pr_example():
    nodes = ((0, -1), (-1, -1), (-1, 1), (1, -1))
    normal = (5, 1, -1, 2)
    weights = {permutation: Fraction(1, 3) for permutation in (
        (1, 3, 4, 2), (1, 4, 2, 3), (3, 2, 1, 4), (4, 1, 3, 2)
    )}
    negative = (1, 4, 3, 2)
    weights[negative] = Fraction(-1, 3)
    block_sums, maximizers = check_violation(nodes, normal, weights, 4, Fraction(13, 3))
    check(block_sums[(2,), (4,)] == 0, "incorrect B[2,4]")
    check(term_slacks(weights, block_sums)[negative] == Fraction(-1, 9),
          "expected w(1432)^2 to exceed the product of its marginals")
    check(all(permutation[1] != 4 for permutation in maximizers),
          "a maximizing permutation uses B[2,4]")
    # Thus mixing any positive fraction of the PR weights with any
    # nonnegative probability on the maximizing face leaves B[2,4] zero
    # and w(1432) negative.
    zero_transversal = (2, 4, 3, 1)
    check(all(block_sums[(row,), (col,)] == 0 for row, col in zip(ROWS, zero_transversal)),
          "incorrect zero permutation diagonal in B")
    print("PR #44345: 70 nonnegative blocks, relative facet at 4, signed mean 13/3, B[2,4] = 0.")


if __name__ == "__main__":
    verify_pr_example()
