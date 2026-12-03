"""Check strict sign changes in the six-variable section tables over the positive orthant."""
from math import prod

from SectionTree import read_sections


# Each pair represents the six positive integer numerators and their common denominator.
POINTS = (
    ((4, 16, 4, 1, 16, 1), 1),
    ((1, 16, 16, 16, 1, 256), 1),
    ((8, 64, 1, 8, 8, 1), 1),
    ((4, 16, 1, 1, 16, 16), 1),
    ((4, 1, 16, 4, 16, 4), 1),
    ((8, 1, 1, 8, 8, 1), 1),
    ((1, 1, 1, 16, 1, 16), 1),
    ((1, 12, 9, 12, 24, 6), 3),
)
POSITIVE_ROWS = {53, 59, 60, 64, 65, 68, 81, 82, 83, 95}


def scaled_value(terms, numerators, denominator):
    """Return denominator^9 times the value at numerators/denominator."""
    powers = [[v**k for k in range(4)] for v in numerators]
    return sum(c * denominator**(9 - sum(e)) * prod(p[i] for p, i in zip(powers, e))
               for e, c in terms)


def check():
    rows = read_sections()[6]
    if len(rows) != 103:
        raise ValueError("Expected the 103 original six-axis tables")
    if any(d <= 0 or any(v <= 0 for v in x) for x, d in POINTS):
        raise ValueError("Every witness must lie in the open orthant")
    positive = set()
    negative = set()
    for j, (_, terms) in enumerate(rows):
        if dict(terms).get((0,) * 6) != 1 or any(sum(e) > 9 for e, _ in terms):
            raise ValueError(f"Unexpected constant or degree on row {j}")
        if all(c > 0 for _, c in terms):
            positive.add(j)
        if any(scaled_value(terms, x, d) < 0 for x, d in POINTS):
            negative.add(j)
    if positive != POSITIVE_ROWS or negative != set(range(len(rows))) - positive:
        raise ValueError("The sign families do not cover the table")
    if scaled_value(rows[34][1], *POINTS[0]) != -1864512:
        raise ValueError("The projected row-34 witness changed")
    print(f"{len(positive)} coefficientwise positive sections; {len(negative)} sections with a negative value.")


if __name__ == "__main__":
    check()
