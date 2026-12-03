"""Evaluate all paired Plücker inequalities at the rational spectral references."""
from fractions import Fraction
from itertools import combinations, product
from math import prod

from CompactSupportCover import canonical, data
from HoldenTriples import BLOCKS
from IsoclinicGlobal import BASIS, PERMS, bracket_coordinates, exceptional_value, require
from SectionTree import read_sections
from SpectralInertia import references


MATCHINGS, SIGNS, LINEAR, _ = bracket_coordinates()
MATCH_INDEX = {p: i for i, p in enumerate(MATCHINGS)}
LABELS = tuple(range(8))
QUARTETS = tuple(q for q in combinations(LABELS, 4) if 0 in q)
PAIRS = tuple(combinations(LABELS, 2))
RECT_INDEX = {q: i for i, q in enumerate(QUARTETS)}
ONES = tuple(sum(row) for row in LINEAR)


def partitions(q):
    a, b, c, d = q
    return (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c)))


def complement(q):
    return tuple(i for i in LABELS if i not in q)


def rectangle_index(q):
    return RECT_INDEX[tuple(sorted(q)) if 0 in q else complement(q)]


CELLS = tuple(tuple(MATCH_INDEX[tuple(sorted(p + r))] for p in partitions(q)[:2]
                    for r in partitions(complement(q))[:2]) for q in QUARTETS)


def paired_indices(first, second):
    return tuple((rectangle_index(first + p), rectangle_index(first + q))
                 for p, q in partitions(complement(first + second)))


ALL_PAIRS = {(first, second): paired_indices(first, second)
             for first, second in combinations(PAIRS, 2) if not set(first) & set(second)}


def alternating_indices():
    matching = ((0, 1), (2, 3), (4, 7), (5, 6))
    signs = {}
    for choice in product(range(2), repeat=4):
        selected = tuple(sorted(edge[i] for edge, i in zip(matching, choice, strict=True)))
        for first, second in partitions(selected):
            signs[tuple(sorted((first, second)))] = (-1) ** sum(choice)
    return signs


ALTERNATING = alternating_indices()


def gap_coordinates(axes, x):
    def coordinate(p):
        return exceptional_value(p, 1) + sum(v for axis, v in zip(axes, x, strict=True)
                                             if {p[i] for i in BLOCKS[axis][0]} == set(BLOCKS[axis][1]))
    return tuple(coordinate(PERMS[i]) for i in BASIS)


def paired_scores(axes, x):
    basis = gap_coordinates(axes, x)
    extend = tuple(sum(a * b for a, b in zip(basis, row, strict=True)) for row in LINEAR)
    k = Fraction(sum(s * u * v**2 for s, u, v in zip(SIGNS, ONES, extend, strict=True)), 2)
    h = Fraction(sum(s * v**3 for s, v in zip(SIGNS, extend, strict=True)), 6)
    require(k != 0, "Expected a finite forced matching height")
    m = h / k
    z = tuple(m * u - v for u, v in zip(ONES, extend, strict=True))
    rectangles = tuple(z[j] * z[l] - z[i] * z[r] for i, j, l, r in CELLS)
    values = {}
    for label, indices in ALL_PAIRS.items():
        a, b, c = (rectangles[i] * rectangles[j] for i, j in indices)
        values[label] = (a - b - c)**2 - 4 * b * c
    return k, m, values


def evaluate_terms(terms, x):
    return sum(c * prod(a**b for a, b in zip(x, powers, strict=True)) for powers, c in terms)


def verify():
    require(len(ALL_PAIRS) == 210 and len(ALTERNATING) == 48, "Incorrect paired indexing")
    actions, axes_of, _ = data()
    row_index = {canonical(axes, actions): i for i, axes in enumerate(axes_of)}
    terms = read_sections()[6]

    for axes, x, _ in references():
        row = row_index.get(canonical(axes, actions))
        k, m, values = paired_scores(axes, x)
        require(sum(values[label] * sign for label, sign in ALTERNATING.items()) == 0,
                "The rational reference must lie on the alternating quartic")
        if row is not None and axes == axes_of[row]:
            require(evaluate_terms(terms[row][1], x) == 0, "Expected a signed section root")
        count = sum(v < 0 for v in values.values())
        require(count > 0, "Expected a strictly negative test at the reference")
        if row == 102:
            require(values[((0, 1), (4, 6))] == -768, "Incorrect pure-cycle test value")
        label = row if row is not None else axes
        print(f"{label}: K={k}, m={m}, {count} negative paired tests")

    obstructions = (
        (63, (1, 3, 3, 2, 9, 2), 45, Fraction(9, 5), 197),
        (96, (1, 3, 3, Fraction(41, 5), 1, 1), Fraction(143, 5), Fraction(369, 143), 198),
    )
    for row, x, expected_k, expected_m, strict in obstructions:
        axes, q = terms[row]
        require(evaluate_terms(q, x) == 0, "Expected a genuine signed-polynomial zero")
        k, m, values = paired_scores(axes, x)
        require((k, m) == (expected_k, expected_m), "Incorrect exact height")
        require(min(values.values()) == 0 and sum(v > 0 for v in values.values()) == strict,
                "All paired signs must hold at this obstruction")
        require(sum(values[label] * sign for label, sign in ALTERNATING.items()) == 0,
                "Expected a zero of the alternating quartic")
        a, b, c, d, e, _ = x
        if row == 63:
            require(b + c + e - a * (b + c) * e == -39, "Expected failure of the merged unitary cap")
            require((1 + b) * (1 + c + a) + e * (1 - b * (c + a)) == -79,
                    "Expected failure of the shifted unitary cap")
        else:
            require((1 + b) * (1 + c) + d * (1 - b * c) == Fraction(-248, 5),
                    "Expected failure of the two-singleton unitary cap")
        print(f"{row}: all 210 tests nonnegative at a section zero outside the projected unitary budget")


if __name__ == "__main__":
    verify()
