"""Verify a fixed H2 facet bound by exact polynomial and matrix arithmetic.

The data give the integer upper triangles and positive denominators of the
Gram blocks, and coefficient lifts for perturbations of the gap. The verifier
reconstructs the polynomials and the integer bases using the standard library.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
import json
from math import lcm, prod
from pathlib import Path

from FacetCertificate import LABELS, PAIRS, PERMS, dot, facets, vertex
from RelaxedWitness import NODE_DENOMINATOR, NODES, NUMERATORS, WEIGHT_DENOMINATOR

HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def multiply_units(i, j):
    if i == 0 or j == 0:
        return 1, i + j
    if i == j:
        return -1, 0
    return (1 if (i, j) in ((1, 2), (2, 3), (3, 1)) else -1), 6 - i - j


def spin_entry(row, col):
    """Return the signed bilinear terms of y ↦ q y conjugate(r)."""
    for a, b in product(LABELS, repeat=2):
        s, h = multiply_units(a, col)
        t, k = multiply_units(h, b)
        if k == row:
            yield a, b, s * t * (1 if b == 0 else -1)


def add_product(target, P, Q, scale):
    for (a, b), c in P.items():
        for (i, j), d in Q.items():
            target[tuple(sorted(a + i)), tuple(sorted(b + j))] += scale * c * d


def permutation_polynomial(sigma, entries):
    parity = (-1)**sum(sigma[i] > sigma[j] for i, j in PAIRS)
    quartic = Counter()
    for factors in product(*(entries[i][sigma[i]] for i in LABELS)):
        q, r, sign = zip(*factors)
        powers = tuple(sorted(q)), tuple(sorted(r))
        quartic[powers] += parity * prod(sign)
    norm_product = {((i, i), (j, j)): 1 for i, j in product(LABELS, repeat=2)}
    result = Counter()
    add_product(result, quartic, norm_product, 1)
    return {m: value for m, value in result.items() if value}


def lifted_vertices(data):
    d, nodes = (data[k] for k in ("node_den", "nodes"))
    require(type(d) is int and d > 0, "Expected a positive node denominator")
    require(len(nodes) == 4 and len({tuple(z) for z in nodes}) == 4 and
            all(len(z) == 2 and all(type(x) is int for x in z) for z in nodes), "Invalid nodes")
    return tuple(vertex(s, nodes, d) for s in PERMS)


def gap_polynomial(record, vertices, planes, entries):
    normal = record["normal"]
    require(len(normal) == 4 and all(type(x) is int for x in normal), "Invalid normal")
    heights = tuple(dot(normal, v) for v in vertices)
    height = max(heights)
    plane = tuple(normal) + (-height,)
    number = record["number"]
    require(type(number) is int and 1 <= number <= len(planes) and planes[number - 1] == plane and
            record["score_max"] == height, "Incorrect numbered support plane")
    contacts = [s for s, h in zip(PERMS, heights) if h == height]
    cleared_gap = Counter()
    components = {i: permutation_polynomial(s, entries) for i, s in enumerate(PERMS)
                  if heights[i] != height}
    for i, p in components.items():
        for monomial, value in p.items():
            cleared_gap[monomial] += value * (height - heights[i])
    return plane, cleared_gap, contacts, components


def transform_term(term, side, j):
    if side == "swap":
        return 1, term[::-1]
    factors = [[multiply_units(j, k) if side == "left" else multiply_units(k, j)
                for k in row] for row in term]
    return (prod(sign for row in factors for sign, _ in row),
            tuple(tuple(sorted(k for _, k in row)) for row in factors))


def character_bases(degree):
    """Use the simultaneous sign spaces of four quaternion actions and swap."""
    terms = tuple(product(combinations_with_replacement(LABELS, degree), repeat=2))
    actions = (*product(("left", "right"), (1, 2)), ("swap", 0))
    remaps = [{m: transform_term(m, side, j) for m in terms} for side, j in actions]
    for signs in product((-1, 1), repeat=len(actions)):
        seen = set()
        basis = []
        for m in terms:
            if m in seen:
                continue
            coefficients = {m: 1}
            consistent = True
            for sign, remap in zip(signs, remaps):
                for n, coefficient in tuple(coefficients.items()):
                    factor, image = remap[n]
                    image_value = sign * factor * coefficient
                    if image in coefficients and coefficients[image] != image_value:
                        consistent = False
                    coefficients[image] = image_value
            seen.update(coefficients)
            if consistent:
                basis.append(coefficients)
        if basis:
            yield basis


def left_spin(q, axis, parameter):
    result = list(q)
    for i, value in enumerate(q):
        sign, row = multiply_units(axis, i)
        result[row] += parameter * sign * value
    return tuple(result)


def contact_points(contacts, degree, entries):
    """Sample signed contacts and adjacent arcs with unnormalized quaternions."""
    quaternion_units = [q for q in product((-1, 0, 1), repeat=4)
                        if sum(x != 0 for x in q) in (1, 2, 4) and next(x for x in q if x) > 0]
    points = {}
    for q, r in product(quaternion_units, repeat=2):
        support = [[j for j in LABELS if sum(s * q[a] * r[b] for a, b, s in entries[i][j])]
                   for i in LABELS]
        if not all(len(row) == 1 for row in support):
            continue
        sigma = tuple(row[0] for row in support)
        if sigma not in contacts:
            continue
        points[q, r] = None
        for i, j in PAIRS:
            swapped = list(sigma)
            swapped[i], swapped[j] = swapped[j], swapped[i]
            if tuple(swapped) not in contacts:
                continue
            axis = j if i == 0 else 6 - i - j
            for t in range(1, degree + 1):
                for u in (t, -t):
                    points[left_spin(q, axis, u), left_spin(r, axis, -u if i == 0 else u)] = None
    return points


def kernel(rows, width):
    """Exact row reduction with pivots chosen from left to right."""
    a = [list(map(Fraction, row)) for row in rows]
    pivots = []
    for j in range(width):
        i = len(pivots)
        k = next((k for k in range(i, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[i], a[k] = a[k], a[i]
        a[i] = [x / a[i][j] for x in a[i]]
        for k, row in enumerate(a):
            if k != i and row[j]:
                a[k] = [x - row[j] * y for x, y in zip(row, a[i])]
        pivots.append(j)
    for j in range(width):
        if j in pivots:
            continue
        x = [0] * width
        x[j] = 1
        for i, k in enumerate(pivots):
            x[k] = -a[i][j]
        yield x


def evaluate(p, q, r):
    return sum(c * prod(q[i] for i in a) * prod(r[j] for j in b) for (a, b), c in p.items())


def reconstruct_bases(contacts, entries):
    degree = 3
    points = contact_points(contacts, degree, entries)
    for block in character_bases(degree):
        rows = [[evaluate(p, q, r) for p in block] for q, r in points]
        basis = []
        for vector in kernel(rows, len(block)):
            p = Counter()
            for t, polynomial in zip(vector, block):
                if t:
                    for monomial, c in polynomial.items():
                        p[monomial] += t * c
            denominator = lcm(*(c.denominator for c in p.values()))
            basis.append({monomial: int(c * denominator) for monomial, c in p.items() if c})
        if basis:
            yield basis


def positive_definite(matrix):
    """Test leading principal minors by fraction-free elimination."""
    n = len(matrix)
    previous = 1
    for i in range(n):
        pivot = matrix[i][i]
        if pivot <= 0:
            return False
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                value = pivot * matrix[j][k] - matrix[j][i] * matrix[i][k]
                quotient, remainder = divmod(value, previous)
                require(remainder == 0, "Fraction-free elimination encountered a remainder")
                matrix[j][k] = quotient
        previous = pivot
    return True


def verify_span(records, components, bases):
    require([r["permutation"] for r in records] == list(components), "Incorrect component indices")
    pairs = [p for basis in bases for p in combinations_with_replacement(basis, 2)]
    for record in records:
        den = record["den"]
        require(type(den) is int and den > 0, "Invalid lift denominator")
        total = Counter()
        for k, c in record["terms"]:
            require(type(k) is int and 0 <= k < len(pairs) and type(c) is int,
                    "Invalid lift term")
            add_product(total, *pairs[k], c)
        expected = components[record["permutation"]]
        require(all(den * expected.get(k, 0) == total[k] for k in expected.keys() | total.keys()),
                "Invalid component coefficient lift")


def decode_gram(gram, bases):
    scale, den, correction_den = (gram[key] for key in ("scale", "denominator", "correction_denominator"))
    require(all(type(x) is int and x > 0 for x in (scale, den, correction_den)),
            "Invalid Gram matrix scale")
    sizes = [len(basis) * (len(basis) + 1) // 2 for basis in bases]
    upper = gram["upper"]
    require(len(upper) == len(bases) and all(len(row) == n and all(type(x) is int for x in row)
                                            for row, n in zip(upper, sizes)), "Invalid Gram block sizes")
    corrections = {}
    size = sum(sizes)
    for i, value in gram["corrections"]:
        require(type(i) is int and 0 <= i < size and i not in corrections and type(value) is int,
                "Invalid Gram correction")
        corrections[i] = value
    offset = 0
    for row in upper:
        yield den * correction_den, [scale * correction_den * value + corrections.get(offset + i, 0)
                                     for i, value in enumerate(row)]
        offset += len(row)


def verify_facet(record, vertices, planes, entries):
    plane, expected, contacts, components = gap_polynomial(record, vertices, planes, entries)
    bases = tuple(reconstruct_bases(contacts, entries))
    require(len(bases) == 32 and len(contacts) == 4, "Unexpected Gram block or contact count")
    total = Counter()
    for basis, (den, upper) in zip(bases, decode_gram(record["gram"], bases)):
        n = len(basis)
        matrix = [[0] * n for _ in range(n)]
        for (i, j), c in zip(combinations_with_replacement(range(n), 2), upper):
            matrix[i][j] = matrix[j][i] = c
            add_product(total, basis[i], basis[j], Fraction((1 if i == j else 2) * c, den))
        require(positive_definite(matrix), "A Gram block is not positive definite")
    require(all(expected[k] == total[k] for k in expected.keys() | total.keys()),
            "Invalid polynomial coefficient identity")
    verify_span(record["span"], components, bases)
    nonzero = sum(value != 0 for value in expected.values())
    codes = ["".join(str(j + 1) for j in s) for s in contacts]
    print(f"Quaternion facet {record['number']}: {len(bases)} exact positive definite blocks, "
          f"{nonzero} nonzero gap coefficients, contacts {', '.join(codes)}.")
    return plane


def verify():
    data = json.loads((HERE / "QuaternionFacet.json").read_text(encoding="utf-8"))
    require(tuple(map(tuple, data["nodes"])) == NODES and data["node_den"] == NODE_DENOMINATOR,
            "Incorrect nonlinear-witness spectrum")
    entries = [[tuple(spin_entry(i, j)) for j in LABELS] for i in LABELS]
    vertices = lifted_vertices(data)
    planes = sorted(facets(vertices))
    require(len(planes) == 71, "Unexpected facet count for the witness spectrum")
    records = data["facets"]
    numbers = [r["number"] for r in records]
    require(numbers == [53, 60, 64, 69, 70, 71],
            "Unexpected quaternion facet list")
    result = tuple(verify_facet(record, vertices, planes, entries) for record in records)
    barycenter_numerator = tuple(dot(NUMERATORS, column) for column in zip(*vertices))
    excesses = [dot(plane[:4], barycenter_numerator) + WEIGHT_DENOMINATOR * plane[4]
                for plane in planes]
    require([i for i, excess in enumerate(excesses, start=1) if excess > 0] == [53, 60],
            "Incorrect facet excesses for the nonlinear-relaxation witness")
    print("All six quaternion facets have exact neighborhood lifts. The relaxed witness exceeds facets 53 and 60.")
    return result


if __name__ == "__main__":
    verify()
