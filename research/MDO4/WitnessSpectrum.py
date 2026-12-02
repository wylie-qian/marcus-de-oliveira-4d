"""Check the full lifted hull for the four-contact RelaxedWitness spectrum.

The 65 positive quadratic decompositions use FacetCertificate's generators.
QuaternionFacet verifies the remaining six supporting planes.
"""
import json
from pathlib import Path

from FacetCertificate import PERMS, dot, facets, vertex, verify_identities
from QuaternionFacet import verify as verify_quaternion_facets
from RelaxedWitness import NODE_DENOMINATOR, NODES


HERE = Path(__file__).resolve().parent
QUATERNION_CONTACTS = {
    ("2143", "2413", "2431", "4213"),
    ("2413", "2431", "3124", "4213"),
    ("2413", "3421", "4123", "4213"),
    ("2413", "3124", "3421", "4213"),
    ("2413", "3124", "3142", "3421"),
    ("2413", "3142", "3421", "4123"),
}


def verify_ordinary(vertices, actual):
    records = json.loads((HERE / "WitnessSpectrum.json").read_text(encoding="utf-8"))
    ordinary = {tuple(record["plane"]) for record in records}
    if len(records) != 65 or len(ordinary) != 65 or not ordinary <= actual:
        raise ValueError("Expected 65 different supporting planes with quadratic certificates")
    return ordinary, verify_identities(records, vertices)


def verify():
    vertices = tuple(vertex(s, NODES, NODE_DENOMINATOR) for s in PERMS)
    actual = facets(vertices)
    if len(actual) != 71:
        raise ValueError("Expected 71 supporting planes in the four-contact witness spectrum")
    ordinary, evaluations = verify_ordinary(vertices, actual)
    data = json.loads((HERE / "QuaternionFacet.json").read_text(encoding="utf-8"))
    if tuple(map(tuple, data["nodes"])) != NODES or data["node_den"] != NODE_DENOMINATOR:
        raise ValueError("The two certificate sets must use the same ordered spectral nodes")
    quaternion = set(verify_quaternion_facets())
    contacts = {
        tuple("".join(str(a + 1) for a in s) for s, v in zip(PERMS, vertices)
              if dot(plane[:4], v) == -plane[4])
        for plane in quaternion
    }
    if quaternion != actual - ordinary or contacts != QUATERNION_CONTACTS:
        raise ValueError("The quaternion certificates must cover exactly the six remaining facets")
    print(f"Witness spectrum: {len(actual)} exact facets, {len(ordinary)} quadratic certificates "
          f"({evaluations} coefficient evaluations), and {len(quaternion)} quaternion certificates.")


if __name__ == "__main__":
    verify()
