"""Check that the rational four-node hull proof persists on an open neighborhood.

For a facet, let Z be its maximizing permutations, let E evaluate at their
unit masses, and let A span the positively weighted generators of its exact
certificate. Every generator of A vanishes under E. Let K be the span of the
block masses times total mass. The rank check

    dim(A + K) = dim(A) + dim E(K)

proves K intersect ker(E) is contained in A. Indeed the rank check says the
kernel of E on A + K has precisely the dimension of A.

Each facet has four affinely independent contact vertices. Their cofactor
normal and their gap vary continuously under perturbation. Strict gaps for
the other points preserve each facet. There are no new facets arbitrarily
close to the base point. Along a sequence of new facets choose four contact
indices and pass to a constant choice and a convergent sequence of unit
normals. The four limiting points belong to a supporting face, hence to
one of the base facets. Its four contacts are independent and determine the
facet uniquely, so the same indices already define a persistent base facet.

The perturbed gap times total mass belongs to K intersect ker(E), since the
lifted coordinates expand into block functions and the same contacts tie.
Choose a linear right inverse for the map taking coefficients to their
combination of generators of A. It sends a sufficiently small change of
the gap to a sufficiently small change of the positive coefficients.
Nonnegativity of every new facet gap follows on a common open neighborhood.
"""

from itertools import combinations_with_replacement, product
from math import gcd

from FacetCertificate import LABELS, PAIRS, PERMS, determinant, dot, read, value, vertex
from FacetCertificate import verify_facet_list, verify_identities


SAMPLES = tuple(combinations_with_replacement(range(len(PERMS)), 2))
BLOCKS = (
    *(('b', i, a) for i, a in product(LABELS, repeat=2)),
    *(('c', i, j, a, b) for (i, j), (a, b) in product(PAIRS, repeat=2)),
)


class Span:
    """Incrementally compute rank by exact integer elimination."""

    def __init__(self):
        self.basis = []

    def add(self, vector):
        for pivot, row in self.basis:
            if vector[pivot]:
                g = gcd(vector[pivot], row[pivot])
                a, b = row[pivot] // g, vector[pivot] // g
                vector = tuple(a*x - b*y for x, y in zip(vector, row))
                d = gcd(*vector)
                if d > 1:
                    vector = tuple(x // d for x in vector)
        pivot = next((i for i, x in enumerate(vector) if x), None)
        if pivot is not None:
            self.basis.append((pivot, vector))

    def rank(self):
        return len(self.basis)


def checked_proofs():
    rational = read('term-cone.json')
    nodes = rational['columns']
    if not determinant([(a, b, a*a + b*b, 1) for a, b in nodes]):
        raise ValueError('The base nodes must lie outside every common circle or line')
    for j in range(1, 4):
        k, l = (i for i in LABELS if i not in (0, j))
        if all(nodes[0][a] + nodes[j][a] == nodes[k][a] + nodes[l][a] for a in range(2)):
            raise ValueError('The base nodes must not form a parallelogram')
    vertices = tuple(vertex(s, nodes, rational['d']) for s in PERMS)
    proofs = read('rational-facets.json')
    supplemental = read('neighborhood.json')
    replacements = {tuple(record['plane']): record for record in supplemental}
    planes = {tuple(record['plane']) for record in proofs}
    if len(replacements) != len(supplemental) or not replacements.keys() <= planes:
        raise ValueError('Duplicate or unrelated supplemental facet')
    proofs = [replacements.get(tuple(record['plane']), record) for record in proofs]
    if len(set(vertices)) != len(PERMS):
        raise ValueError('The base-point vertices must be distinct')
    verify_facet_list(proofs, vertices)
    checks = verify_identities(proofs, vertices)
    return vertices, proofs, checks


def verify_neighborhood():
    vertices, proofs, checks = checked_proofs()
    cache = {}

    def evaluations(term):
        key = tuple(term)
        if key not in cache:
            cache[key] = tuple(value(key, PERMS[i], PERMS[j]) for i, j in SAMPLES)
        return cache[key]

    block_vectors = tuple(map(evaluations, BLOCKS))
    for record in proofs:
        *normal, offset = record['plane']
        contacts = [i for i, v in enumerate(vertices) if dot(normal, v) + offset == 0]
        if len(contacts) != 4:
            raise ValueError(f'Expected four contacts at facet {record["plane"]}')
        # Values at 2 e_i suffice since the expressions are quadratic.
        positions = [SAMPLES.index((i, i)) for i in contacts]
        combined, restricted = Span(), Span()
        for _, *term in record['terms']:
            vector = evaluations(term)
            if any(vector[i] for i in positions):
                raise ValueError(f'A generator does not vanish at all contacts {term}')
            combined.add(vector)
        initial_rank = combined.rank()
        for vector in block_vectors:
            combined.add(vector)
            restricted.add(tuple(vector[i] for i in positions))
        if combined.rank() != initial_rank + restricted.rank():
            raise ValueError(f'Insufficient span at facet {record["plane"]}')

    print(f'{len(proofs)} simplicial facets, {checks} exact identities, all span checks passed.')


if __name__ == '__main__':
    verify_neighborhood()
