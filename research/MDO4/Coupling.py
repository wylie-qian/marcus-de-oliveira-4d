"""Verify the obstruction to a spectrum-independent law for every row order.

The matrix specializes Drury's orthogonal family (1992, Section 4) and is a
sign-conjugated transpose of Holden's U_0 (2026, Section 8). This certificate
checks the additional implication from matching the normalized lift for all
spectra to matching the pair marginals.
https://doi.org/10.1016/0024-3795(92)90296-M
https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-mi05-2026-09-13/report.tex
"""

from fractions import Fraction
from itertools import combinations, permutations
from math import prod


LABELS = (1, 2, 3, 4)
PERMUTATIONS = tuple(permutations(LABELS))
PAIRS = tuple(combinations(LABELS, 2))
DENOMINATOR = 7
MATRIX = (
    (1, 4, 4, 4),
    (-4, 1, 4, -4),
    (-4, -4, 1, 4),
    (-4, 4, -4, 1),
)
WITNESS = (
    ((3, 4), (1, 2), 1),
    ((1, 2), (1, 3), 1),
    ((3, 4), (1, 3), 1),
    ((2, 4), (1, 3), 1),
    ((1, 4), (1, 4), -1),
)


def entry(row, column):
    return MATRIX[row - 1][column - 1]


def minor(rows, columns):
    r, s = rows
    x, y = columns
    return entry(r, x) * entry(s, y) - entry(r, y) * entry(s, x)


def determinant_term(permutation):
    inversions = sum(permutation[r - 1] > permutation[s - 1] for r, s in PAIRS)
    return (-1) ** inversions * prod(
        entry(row, column) for row, column in zip(LABELS, permutation)
    )


def pair_event(permutation, rows, columns):
    return int({permutation[row - 1] for row in rows} == set(columns))


def pair_event_from_lift(permutation, rows, columns, i, j, l):
    """Express a pair event using coefficients of the normalized P and Q."""
    rows, columns = set(rows), set(columns)
    if i not in rows:
        rows = set(LABELS) - rows
        columns = set(LABELS) - columns

    # The degree-two coefficients of P and Q give these two pair events.
    if rows in ({i, j}, {i, l}):
        return pair_event(permutation, rows, columns)

    # The two linear coefficients of P indexed by columns give the first term.
    # Of the three row pairs containing i, exactly one maps to columns when
    # permutation[i - 1] belongs to columns.
    return (
        int(permutation[i - 1] in columns)
        - pair_event(permutation, (i, j), columns)
        - pair_event(permutation, (i, l), columns)
    )


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    for r in LABELS:
        for s in LABELS:
            scalar_product = sum(entry(r, x) * entry(s, x) for x in LABELS)
            require(
                scalar_product == (DENOMINATOR**2 if r == s else 0),
                f"Incorrect row inner product for {r}, {s}",
            )

    terms = {permutation: determinant_term(permutation) for permutation in PERMUTATIONS}
    denominator = DENOMINATOR**4
    require(sum(terms.values()) == denominator, "The matrix must have determinant one")
    for rows in PAIRS:
        for columns in PAIRS:
            marginal = sum(
                term * pair_event(permutation, rows, columns)
                for permutation, term in terms.items()
            )
            require(marginal == minor(rows, columns) ** 2, f"Incorrect marginal {rows}, {columns}")

    values = {
        permutation: sum(
            sign * pair_event(permutation, rows, columns)
            for rows, columns, sign in WITNESS
        )
        for permutation in PERMUTATIONS
    }
    require(max(values.values()) == 1, "The witness's maximum on permutations must be one")
    for _, i, j, l in PERMUTATIONS:
        for permutation in PERMUTATIONS:
            for rows in PAIRS:
                for columns in PAIRS:
                    recovered = pair_event_from_lift(permutation, rows, columns, i, j, l)
                    require(
                        recovered == pair_event(permutation, rows, columns),
                        f"Incorrect recovery of {rows}, {columns} for row order {i}, {j}, {l}",
                    )

    witness = Fraction(
        sum(term * values[permutation] for permutation, term in terms.items()),
        denominator,
    )
    require(witness == Fraction(2559, 2401) > max(values.values()), "No strict witness gap")
    print(f"Witness on signed weights: {witness}; maximum on permutations: 1")
    print("Normalized lift coefficients recover every tested pair marginal for all 24 row orders.")


if __name__ == "__main__":
    main()
