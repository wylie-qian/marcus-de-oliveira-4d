"""Check the four projections on every degree-ten homogeneous monomial."""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import re


def read_weights():
    source = Path(__file__).with_suffix(".lean").read_text(encoding="utf8")
    block = source.split("def weights :", 1)[1].split("\n\n", 1)[0]
    weights = [tuple(map(int, row.split(","))) for row in re.findall(r"!\[([\d, ]+)\]", block)]
    if len(weights) != 4 or any(len(row) != 7 or row[-1] != 0 for row in weights):
        raise ValueError("Expected four projections on six coordinates and a homogenizer")
    return weights


def counted_bits(weights, degree):
    """Track exponents reached at least once and at least twice."""
    seen = [1] + [0] * degree
    repeated = [0] * (degree + 1)
    for weight in weights:
        for d in range(1, degree + 1):
            incoming = seen[d - 1] << weight
            repeated[d] |= (repeated[d - 1] << weight) | (seen[d] & incoming)
            seen[d] |= incoming
    return seen[degree], repeated[degree]


def check():
    weights = read_weights()
    degree = 10
    words = list(combinations_with_replacement(range(7), degree))
    if len(words) != comb(16, 6):
        raise ValueError("Wrong number of monomials")
    unresolved = set(words)
    counts = []
    for row in weights:
        keys = {word: sum(row[i] for i in word) for word in words}
        multiplicities = Counter(keys.values())
        direct_seen = sum(1 << k for k in multiplicities)
        direct_repeated = sum(1 << k for k, n in multiplicities.items() if n > 1)
        if counted_bits(row, degree) != (direct_seen, direct_repeated):
            raise ValueError("Degree recurrence disagrees with explicit monomial counts")
        unresolved = {word for word in unresolved if multiplicities[keys[word]] > 1}
        counts.append(len(unresolved))
    if counts != [1223, 158, 16, 0]:
        raise ValueError(f"Unexpected unresolved counts: {counts}")
    print(f"{len(words)} monomials; unresolved after each projection: {counts}")


if __name__ == "__main__":
    check()
