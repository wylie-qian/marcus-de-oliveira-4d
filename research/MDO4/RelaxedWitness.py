"""Exact counterexample with all 70 block and 24 squared-term constraints.

The two spectra use the same signed weights and the row order (1, 2, 3, 4).
NUMERATORS indexes permutations in lexicographic order. The smaller spectrum
also gives a counterexample for every row order by a change of spectral nodes.
Run directly with standard Python, including with -OO.
"""

from fractions import Fraction
from itertools import combinations, permutations
from math import prod

from Certificate import (
    PERMUTATIONS, affine_dimension, check, check_violation, gaussian_product, term_slacks, vertex,
)
from FacetCertificate import determinant, difference, dot


NODE_DENOMINATOR = 10_000
NODES = ((7775, 8605), (3449, 0), (-4558, -2206), (-1395, 566))
NORMAL = (
    179_089_552_782_710_737,
    -514_811_884_546_034_110,
    -2_206_758_324_832_544_000,
    2_206_698_880_192_352_000,
)
WEIGHT_DENOMINATOR = 10_000
NUMERATORS = (
    0, 37, -7, 58, -25, -3,
    37, 6643, -25, 982, 468, 58,
    58, 468, -3, -25, 7, 69,
    982, -25, 58, -7, 69, 126,
)
CONTACTS = ((2, 1, 4, 3), (2, 4, 1, 3), (2, 4, 3, 1), (4, 2, 1, 3))
MAXIMUM = Fraction(168_008_341_433_548_539_140_354_730_000, NODE_DENOMINATOR**3)
MEAN = Fraction(1_681_219_990_765_676_362_694_131_699_290_000,
                WEIGHT_DENOMINATOR * NODE_DENOMINATOR**3)

SMALL_NODE_DENOMINATOR = 59
SMALL_NODES = ((49, 48), (20, 0), (-27, -12), (-8, 3))
SMALL_NORMAL = (24_905, -77_352, -321_265, 361_130)
SMALL_CONTACTS = ((2, 1, 4, 3), (2, 3, 4, 1), (2, 4, 1, 3), (2, 4, 3, 1), (4, 1, 2, 3))
SMALL_MAXIMUM = Fraction(4_836_022_320, SMALL_NODE_DENOMINATOR**3)
SMALL_MEAN = Fraction(48_395_996_866_936, WEIGHT_DENOMINATOR * SMALL_NODE_DENOMINATOR**3)


def gaussian_add(left, right):
    return (left[0] + right[0], left[1] + right[1])


def gaussian_neg(z):
    return (-z[0], -z[1])


def gaussian_divide(z, w):
    a, b = w
    norm_sq = a*a + b*b
    real, imag = gaussian_product(z, (a, -b))
    return (Fraction(real, norm_sq), Fraction(imag, norm_sq))


def form_determinant(left, right):
    return gaussian_add(gaussian_product(left[0], right[1]),
                        gaussian_neg(gaussian_product(left[1], right[0])))


def verify_spectrum(nodes, normal, weights, maximum, mean, contacts):
    check(len(set(nodes)) == len(nodes) == 4, "The four spectral nodes must be distinct")
    blocks, actual_contacts = check_violation(nodes, normal, weights, maximum, mean)
    check(actual_contacts == contacts, "Incorrect maximizing permutations")
    print(f"{len(contacts)} contacts. Height {maximum}, signed mean {mean}, excess {mean - maximum}.")
    return blocks


def change_row_order(nodes, normal, order):
    """Express the same product of four linear factors in the given row order."""
    zero, one = (Fraction(0), Fraction(0)), (Fraction(1), Fraction(0))
    alpha, beta = (normal[0], -normal[1]), (normal[2], -normal[3])
    forms = ((one, zero), (one, one), (beta, alpha), (zero, one))
    i, j, l, k = (forms[row] for row in order)
    ij, ik = form_determinant(i, j), form_determinant(i, k)
    # For L_k = mu L_i + nu L_j and L_l = kappa L_i + lambda L_k, set
    # c' = -mu L_i(c) / L_k(c), so 1+c' = nu L_j(c) / L_k(c).
    mu = gaussian_divide(form_determinant(k, j), ij)
    nu = gaussian_divide(ik, ij)
    kappa = gaussian_divide(form_determinant(l, k), ik)
    lam = gaussian_divide(form_determinant(i, l), ik)

    def value(form, z):
        return gaussian_add(gaussian_product(form[0], z), form[1])

    new_nodes = tuple(gaussian_neg(gaussian_divide(gaussian_product(mu, value(i, z)), value(k, z)))
                      for z in nodes)
    factor = gaussian_neg(one)
    for z in nodes:
        factor = gaussian_product(factor, value(k, z))
    factor = gaussian_divide(factor, gaussian_product(mu, nu))
    # The common factor restores the original product, including the omitted row.
    a = gaussian_product(factor, lam)
    b = gaussian_neg(gaussian_divide(gaussian_product(factor, kappa), mu))
    return new_nodes, (a[0], -a[1], b[0], -b[1])


def adjacent_facet(vertices, contacts):
    """In the six rank-two cases, adjoin the vertex at permutation 3142."""
    extra = (3, 1, 4, 2)
    for face in combinations(contacts, 3):
        origin, *others = (vertices[p] for p in (*face, extra))
        rows = [difference(v, origin) for v in others]
        normal = tuple((-1)**j * determinant([row[:j] + row[j+1:] for row in rows])
                       for j in range(4))
        if any(normal):
            heights = [dot(normal, v) for v in vertices.values()]
            if dot(normal, origin) == min(heights):
                normal = tuple(-a for a in normal)
            return normal, tuple(sorted((*contacts, extra)))
    raise ValueError("The six listed vertices must span three affine dimensions")


def verify_all_orders(nodes, weights):
    scores = {p: dot(SMALL_NORMAL, vertex(nodes, p)) for p in PERMUTATIONS}
    refinements = 0
    for order in permutations(range(4)):
        nodes_new, normal = change_row_order(nodes, SMALL_NORMAL, order)
        check(len(set(nodes_new)) == 4, "The transformed nodes must remain distinct")
        relabeled = {p: tuple(p[row] for row in order) for p in PERMUTATIONS}
        vertices = {p: vertex(nodes_new, relabeled[p]) for p in PERMUTATIONS}
        check(any(normal[2:]), "The transformed functional must act on the second coordinate")
        check(all(dot(normal, v) == scores[p] for p, v in vertices.items()),
              "Changing the row order must preserve the scores")
        check(affine_dimension(vertices.values()) == 4, "The transformed lifted hull must span four dimensions")
        contacts = SMALL_CONTACTS
        if affine_dimension([vertices[p] for p in contacts]) == 2:
            normal, contacts = adjacent_facet(vertices, contacts)
            refinements += 1

        # Re-run the fixed-order checks after relabeling the weights. The same
        # abstract weight array is used on the original permutation labels.
        new_weights = {relabeled[p]: w for p, w in weights.items()}
        heights = {p: dot(normal, v) for p, v in vertices.items()}
        maximum = max(heights.values())
        mean = sum(weights[p] * h for p, h in heights.items())
        blocks, actual_contacts = check_violation(nodes_new, normal, new_weights, maximum, mean)
        check(actual_contacts == tuple(sorted(relabeled[p] for p in contacts)), "Incorrect transported facet")
        check(min(term_slacks(new_weights, blocks).values()) > 0, "A transported term bound fails")
    check(refinements == 6, "Six row orders require adjacent facets")
    print("The same weights violate a nonvertical relative facet for all 24 row orders.")


def verify():
    nodes = tuple((Fraction(x, NODE_DENOMINATOR), Fraction(y, NODE_DENOMINATOR)) for x, y in NODES)
    nodes_small = tuple((Fraction(x, SMALL_NODE_DENOMINATOR), Fraction(y, SMALL_NODE_DENOMINATOR))
                        for x, y in SMALL_NODES)
    weights = dict(zip(PERMUTATIONS, (Fraction(w, WEIGHT_DENOMINATOR) for w in NUMERATORS)))
    check(len(weights) == len(PERMUTATIONS) == 24, "An atom is missing")
    block_masses = verify_spectrum(nodes, NORMAL, weights, MAXIMUM, MEAN, CONTACTS)
    verify_spectrum(nodes_small, SMALL_NORMAL, weights, SMALL_MAXIMUM, SMALL_MEAN, SMALL_CONTACTS)
    check(min(block_masses.values()) == Fraction(1, 10_000), "Incorrect minimum block mass")
    slacks = term_slacks(weights, block_masses)
    check(len(slacks) == 24 and min(slacks.values()) == Fraction(81, 62_500_000_000),
          "Incorrect minimum squared-term slack")

    print(f"{len(block_masses)} positive block masses and {len(slacks)} strict squared-term inequalities.")

    # The ordered (1,4) -> (1,4) event has just two permutations. Their
    # individual caps are incompatible with the value forced by B and C via
    # the ordered-pair identity. This excludes every weight array with these
    # same block masses, even if the individual weights are changed.
    pair = (1, 4)
    atoms = tuple(p for p in PERMUTATIONS if (p[0], p[3]) == pair)
    bounds = (Fraction(36, 10**6), Fraction(7218, 10**7))

    def singleton(i, a):
        return block_masses[(i,), (a,)]

    check(len(atoms) == len(bounds), "Missing atom in ordered pair")
    check(all(bound**2 == prod(singleton(i, a) for i, a in enumerate(p, start=1))
              for p, bound in zip(atoms, bounds)), "Incorrect atom bound in ordered pair")
    expected = (block_masses[pair, pair] + singleton(1, 1) * singleton(4, 4)
                - singleton(1, 4) * singleton(4, 1)) / 2
    check(expected == -Fraction(323_609, 200_000_000), "Incorrect forced ordered-pair mass")
    shortfall = abs(expected) - sum(bounds)
    check(shortfall == Fraction(172_049, 200_000_000), "The prescribed block fiber must be excluded")
    print(f"The forced ordered-pair mass exceeds its absolute cap by {shortfall}.")
    verify_all_orders(nodes_small, weights)


if __name__ == "__main__":
    verify()
