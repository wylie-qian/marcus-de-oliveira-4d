"""Verify the facet that obstructs the separate seven-gap bound.

All heights use the common scale 6**3. The seven-gap comparison is a
proposed sufficient step for absorbing a group of terms in a signed
representation. See SevenFacet.lean for the unitary bound at this facet.
"""

from Certificate import affine_dimension, check
from FacetCertificate import PERMS, dot, vertex


def verify():
    nodes = ((-1, 6), (6, -4), (-1, 5), (-6, 6))
    normal = (1, -5, -2, -2)
    vertices = {"".join(str(i + 1) for i in s): vertex(s, nodes, 6) for s in PERMS}
    heights = {s: dot(normal, point) for s, point in vertices.items()}
    maximum = max(heights.values())
    maximizers = tuple(s for s, h in heights.items() if h == maximum)
    check(maximum == 240 and maximizers == ("2341", "3421", "4132", "4312"),
          "incorrect supporting height or contact set")
    check(affine_dimension(vertices.values()) == 4 and
          affine_dimension([vertices[s] for s in maximizers]) == 3,
          "the supporting plane must be a relative facet")

    seven = ("2143", "3412", "4321", "1423", "3241", "4132", "2314")
    substituted = sum(heights[s] for s in seven) - heights["1234"]
    check(substituted == 1488 and 6 * maximum == 1440 and substituted > 6 * maximum,
          "the separate seven-term substitution must exceed the support bound")
    print("Seven-term relaxation at a relative facet: 1488 > 1440 (heights scaled by 6^3).")


if __name__ == "__main__":
    verify()
