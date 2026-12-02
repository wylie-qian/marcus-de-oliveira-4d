"""Verify the extreme rays of the pointwise nonnegative S4 block functions.

Drury's 1992 paper, Section 4, gives the three facet types for the polytope of
second-compound permutation features. See DOI 10.1016/0024-3795(92)90296-M
and Example 3.1 of Homadi's 2017 thesis. The count below is an independent
enumeration and identifies the third type with Holden's f_{pi,epsilon}.
Drury's 2004 Proposition 4.1 treats the cone of nonnegative combinations of
block indicators. See DOI 10.13001/1081-3810.1131.

Let L(g) = sum_sigma w_sigma g(sigma). The block marginals of a unitary are
nonnegative, so L is nonnegative on the singleton and pair rays. On Holden's
48 exceptional functions L(f_{pi,epsilon}) = -2 h_{pi,epsilon}. If all h are
nonpositive, the complete ray list makes L nonnegative on every pointwise
nonnegative block function. The total mass is one. Finite-dimensional affine
separation then puts the vector of all L(block) in the hull of the permutation
feature vectors. A separating affine function otherwise gives a nonnegative
block function g with L(g) < 0, since constants are in the block span. The
resulting single probability law reproduces every spectrum and every row
order by expanding products in the block basis.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, lcm


LABELS = range(4)
PERMS = tuple(permutations(LABELS))
PAIRS = tuple(combinations(LABELS, 2))
SINGLETONS = {
    tuple(int(p[i] == a) for p in PERMS)
    for i, a in product(LABELS, repeat=2)
}
PAIR_EVENTS = {
    tuple(int({p[i] for i in I} == set(J)) for p in PERMS)
    for I, J in product(PAIRS, repeat=2)
}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def row_reduce(matrix):
    rows = [list(map(Fraction, row)) for row in matrix]
    pivots = []
    for column in range(len(rows[0])):
        first = len(pivots)
        pivot = next((i for i in range(first, len(rows)) if rows[i][column]), None)
        if pivot is None:
            continue
        rows[first], rows[pivot] = rows[pivot], rows[first]
        divisor = rows[first][column]
        rows[first] = [entry / divisor for entry in rows[first]]
        for i, row in enumerate(rows):
            if i != first and row[column]:
                factor = row[column]
                rows[i] = [a - factor * b for a, b in zip(row, rows[first])]
        pivots.append(column)
        if len(pivots) == len(rows):
            break
    return rows, pivots


def primitive(vector):
    divisor = gcd(*vector)
    check(divisor > 0, 'A ray must have a nonzero direction')
    return tuple(entry // divisor for entry in vector)


def zero_mask(ray, coordinates):
    return sum(1 << i for i in coordinates if ray[i] == 0)


def initial_cone():
    indicators = sorted(SINGLETONS | PAIR_EVENTS)
    _, columns = row_reduce(zip(*indicators))
    basis = [indicators[i] for i in columns]
    dimension = len(basis)
    check(dimension == 14, 'The block span must have dimension 14')
    _, coordinates = row_reduce(basis)
    chosen_rows = [tuple(vector[j] for vector in basis) for j in coordinates]
    identity = [tuple(int(i == j) for j in range(dimension)) for i in range(dimension)]
    reduced, pivots = row_reduce([row + unit for row, unit in zip(chosen_rows, identity)])
    check(pivots == list(range(dimension)), 'The first coordinate restriction must be invertible')
    inverse = [row[dimension:] for row in reduced]
    rays = set()
    for column in zip(*inverse):
        entries = [sum(a * b for a, b in zip(row, column)) for row in zip(*basis)]
        denominator = lcm(*(entry.denominator for entry in entries))
        rays.add(primitive([int(denominator * entry) for entry in entries]))
    check(len(rays) == dimension, 'The initial cone must be simplicial')
    return rays, coordinates


def extreme_rays():
    rays, coordinates = initial_cone()
    remaining = [i for i in range(len(PERMS)) if i not in coordinates]
    for i in remaining:
        masks = {ray: zero_mask(ray, coordinates) for ray in rays}
        above = [ray for ray in rays if ray[i] > 0]
        below = [ray for ray in rays if ray[i] < 0]
        next_rays = {ray for ray in rays if ray[i] >= 0}

        # An extremal ray newly created by the cut is in a two-dimensional
        # face of the old cone. A higher-dimensional old face meets the cut
        # in dimension at least two near a relative interior point. The
        # common active coordinates determine the smallest face containing
        # two rays. In a pointed cone this face is two-dimensional exactly
        # when only those two rays share all the common active coordinates.
        for a, b in product(above, below):
            common = masks[a] & masks[b]
            if sum(mask & common == common for mask in masks.values()) == 2:
                next_rays.add(primitive([a[i] * y - b[i] * x for x, y in zip(a, b)]))
        rays = next_rays
        coordinates.append(i)
    return rays


def exceptional_value(p, sign):
    chi = int({p[0], p[1]} in ({0, 2}, {1, 3})) - int({p[0], p[2]} in ({0, 1}, {2, 3}))
    fixed = sum(p[i] == i for i in LABELS)
    numerator = fixed + sign * chi
    check(numerator in (0, 2, 4), 'An exceptional value must be zero, one, or two')
    return numerator // 2


def exceptional_rays():
    rays = set()
    for center, sign in product(PERMS, (-1, 1)):
        inverse = tuple(center.index(a) for a in LABELS)
        ray = tuple(exceptional_value(tuple(inverse[a] for a in p), sign) for p in PERMS)
        check(Counter(ray) == {0: 13, 1: 10, 2: 1}, 'Incorrect exceptional support')
        rays.add(ray)
    return rays


def contact_counts(rays, exceptional):
    dimension = len(PERMS)
    all_coordinates = (1 << dimension) - 1
    masks = [(zero_mask(ray, range(dimension)), ray in exceptional) for ray in rays]
    counts = Counter()
    for contact in combinations(range(dimension), 4):
        required = sum(1 << i for i in contact)
        closure, exceptions = all_coordinates, 0
        for mask, kind in masks:
            if mask & required == required:
                closure &= mask
                exceptions += kind
        counts[closure == required, exceptions] += 1
    return counts


def verify():
    actual = extreme_rays()
    exceptional = exceptional_rays()
    check(len(SINGLETONS) == 16 and len(PAIR_EVENTS) == 18 and len(exceptional) == 48,
          'Incorrect count of the prescribed ray types')
    check(len(actual) == 82 and actual == SINGLETONS | PAIR_EVENTS | exceptional,
          'The prescribed ray list must match exact enumeration')

    # A contact set is closed if no other permutation is forced to have gap
    # zero by the vanishing of these four scores. Every closed four-contact
    # set lies in at least one exceptional zero locus.
    counts = contact_counts(actual, exceptional)
    check(counts == {(False, 0): 834, (True, 1): 480, (True, 2): 1536, (True, 3): 2880,
                     (True, 4): 3504, (True, 5): 288, (True, 6): 1080, (True, 8): 24},
          'Incorrect closure statistics')
    print('82 exact extreme rays in dimension 14 (16 singleton, 18 pair, 48 exceptional).')
    print('All 9,792 closed four-contact sets lie in an exceptional zero locus.')


if __name__ == '__main__':
    verify()
