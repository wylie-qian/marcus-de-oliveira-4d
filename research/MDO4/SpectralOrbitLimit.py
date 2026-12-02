"""A fixed-order obstruction to the principal product relaxation.

One genuine spectral facet has a signed violation with all block masses
positive and all 144 principal product inequalities strict. The product
inequalities use the positive part of the exceptional expectation, so the
check includes all centers and both signs. The original atom-square
inequalities fail at ten permutations. Only the standard library is needed.
"""

from fractions import Fraction
from itertools import combinations, product

from BlockCone import exceptional_value
from Certificate import (
    PERMUTATIONS, affine_dimension, check, check_violation, term_slacks, vertex,
)


NODE_NUMERATORS = ((5, -3), (-7, 3), (10, -9), (5, 2))
NORMAL = (-60_979, -145_911, -129_875, -87_825)
CONTACTS = ((1, 3, 4, 2), (2, 4, 1, 3), (3, 4, 1, 2), (4, 3, 2, 1))
NUMERATORS = {
    1324: 100, 1423: -120, 1432: 100, 2134: -100, 2143: 101,
    2413: 20, 3421: 120, 4123: 20, 4312: 100,
}


def code(permutation):
    return int(''.join(map(str, permutation)))


def positive_obstruction(weights, center, sign):
    expectation = sum(w * exceptional_value(tuple(center.index(a) for a in permutation), sign)
                      for permutation, w in weights.items())
    return max(-expectation / 2, 0)


def verify():
    nodes = tuple(tuple(Fraction(x, 5) for x in z) for z in NODE_NUMERATORS)
    # The small uniform component makes the 70 linear block requirements
    # and all principal product inequalities strict.
    mix = Fraction(1, 100_000)
    weights = {p: (1 - mix) * Fraction(NUMERATORS.get(code(p), 0), 341) + mix/24
               for p in PERMUTATIONS}
    maximum = Fraction(5_513_508, 25)
    excess = Fraction(6_658_730_669, 852_500_000)
    block_masses, contacts = check_violation(nodes, NORMAL, weights, maximum, maximum + excess)
    check(len(set(nodes)) == 4, 'The spectral nodes must be distinct')
    check(affine_dimension(vertex(nodes, p) for p in PERMUTATIONS) == 4,
          'The lifted hull must be full dimensional')
    check(contacts == CONTACTS, 'Incorrect maximizing permutations')
    check(min(block_masses.values()) == Fraction(1, 600_000), 'Incorrect minimum block mass')

    count = 0
    positive_branches = []
    for center, sign in product(PERMUTATIONS, (-1, 1)):
        tau = positive_obstruction(weights, center, sign)
        if tau:
            positive_branches.append((center, sign))
        masses = tuple(block_masses[(1, j), tuple(sorted((center[0], center[j - 1])))]
                       for j in (2, 3, 4))
        for left, right in combinations(masses, 2):
            check(tau**2 < left * right, f'A principal product bound fails at {code(center)}')
            count += 1
    check(count == 144, 'Incorrect number of principal product conditions')
    check(positive_branches == [((1, 2, 3, 4), -1)], 'Incorrect positive obstruction branch')

    slacks = term_slacks(weights, block_masses)
    failures = sum(x < 0 for x in slacks.values())
    check(failures == 10, 'Incorrect number of failed original atom bounds')
    print(f'70 strictly positive blocks, {count} strict principal product inequalities.')
    print(f'Signed mean exceeds the relative facet height by {excess}.')
    print(f'The original atom-square bounds fail at {failures} permutations.')


if __name__ == '__main__':
    verify()
