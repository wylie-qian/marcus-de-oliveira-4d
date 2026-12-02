"""Verify that all 71 facet bounds persist near the nonlinear-witness spectrum."""
import json
from pathlib import Path

from FacetCertificate import PERMS, dot, facets, value, vertex, verify_identities
from Neighborhood import BLOCKS, SAMPLES, Span
from RelaxedWitness import NODE_DENOMINATOR, NODES
from WitnessSpectrum import verify as verify_base_spectrum


HERE = Path(__file__).resolve().parent
SUPPLEMENTED = (29, *range(32, 41), 42, 43, *range(45, 49))
PROJECTED = 44


def projected_blocks(plane, contacts):
    """Check that the persistent plane is controlled by the P coordinate."""
    expected = ((0, 1, 2, 3), (0, 1, 3, 2), (1, 0, 2, 3), (1, 0, 3, 2))
    a, b = (NODES[0][j] - NODES[1][j] for j in range(2))
    if tuple(PERMS[i] for i in contacts) != expected or plane[:4] != (b, -a, 0, 0):
        raise ValueError("Incorrect P-projection contact certificate")
    return tuple(term for term in BLOCKS if term[:2] == ('b', 0) or term[:3] == ('c', 0, 1))


def verify_span(record, contacts, blocks, evaluations):
    positions = tuple(SAMPLES.index((i, i)) for i in contacts)
    combined, restricted = Span(), Span()
    for coefficient, *term in record["terms"]:
        v = evaluations(tuple(term))
        if coefficient <= 0 or any(v[i] for i in positions):
            raise ValueError("A positive generator fails a contact condition")
        combined.add(v)
    initial_rank = combined.rank()
    for term in blocks:
        v = evaluations(term)
        combined.add(v)
        restricted.add(tuple(v[i] for i in positions))
    if combined.rank() != initial_rank + restricted.rank():
        raise ValueError(f"Insufficient contact-vanishing span for {record['plane']}")


def verify():
    verify_base_spectrum()
    vertices = tuple(vertex(s, NODES, NODE_DENOMINATOR) for s in PERMS)
    if len(set(vertices)) != len(vertices):
        raise ValueError("The lifted vertices must be distinct")
    planes = sorted(facets(vertices))
    numbers = {p: i for i, p in enumerate(planes, start=1)}
    ordinary = json.loads((HERE / "WitnessSpectrum.json").read_text(encoding="utf-8"))
    extra = json.loads((HERE / "WitnessNeighborhood.json").read_text(encoding="utf-8"))
    replacements = {tuple(r["plane"]): r for r in extra}
    if tuple(sorted(numbers.get(p, 0) for p in replacements)) != SUPPLEMENTED or len(extra) != len(replacements):
        raise ValueError("Incorrect ordinary facet supplements")
    checks = verify_identities(extra, vertices)
    cache = {}

    def evaluations(term):
        if term not in cache:
            cache[term] = tuple(value(term, PERMS[i], PERMS[j]) for i, j in SAMPLES)
        return cache[term]

    for record in ordinary:
        plane = tuple(record["plane"])
        normal, offset = plane[:4], plane[4]
        contacts = [i for i, v in enumerate(vertices) if dot(normal, v) + offset == 0]
        if len(contacts) != 4:
            raise ValueError("Expected four contacts on each ordinary facet")
        blocks = projected_blocks(plane, contacts) if numbers[plane] == PROJECTED else BLOCKS
        verify_span(replacements.get(plane, record), contacts, blocks, evaluations)
    print(f"Witness neighborhood: 65 exact quadratic span checks, {len(extra)} supplements "
          f"({checks} coefficient evaluations), and six exact quaternion span checks.")


if __name__ == "__main__":
    verify()
