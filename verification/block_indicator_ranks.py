"""Compute the exact rational ranks of unordered block indicators on S4, S5 and S6.

For equally sized sets I and J, the row indexed by (I, J) has entry one at
permutation p precisely when p(I) = J. Complementary pairs have identical
rows, so cardinalities through floor(n/2) give the entire span.
"""

from itertools import combinations, permutations
from math import factorial, gcd


def extend_basis(basis, vector):
    """Eliminate using primitive integer rows, which preserves rational rank."""
    for pivot in sorted(basis):
        if vector[pivot] == 0:
            continue
        reference = basis[pivot]
        a, b = vector[pivot], reference[pivot]
        common = gcd(a, b)
        a, b = a // common, b // common
        vector = [b * x - a * y for x, y in zip(vector, reference)]
        divisor = gcd(*vector)
        if divisor > 1:
            vector = [x // divisor for x in vector]

    pivot = next((j for j, x in enumerate(vector) if x), None)
    if pivot is not None:
        basis[pivot] = vector


def cumulative_ranks(n):
    perms = tuple(permutations(range(n)))
    basis = {}
    ranks = []
    for k in range(n // 2 + 1):
        subsets = tuple(combinations(range(n), k))
        for source in subsets:
            images = [tuple(sorted(p[i] for i in source)) for p in perms]
            for target in subsets:
                extend_basis(basis, [int(image == target) for image in images])
        ranks.append(len(basis))
    return ranks


if __name__ == '__main__':
    print('n  permutations  ranks through successive block sizes k = 0, 1, ...')
    for dimension in (4, 5, 6):
        print(dimension, factorial(dimension), cumulative_ranks(dimension))
