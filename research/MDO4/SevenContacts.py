"""Count seven-contact patterns inside one exceptional zero set.

Run with --list to print all classes, or --remaining to print the open tests.
Permutations in the output use one-based row-to-column notation.
"""
from collections import Counter
from itertools import combinations
import sys

from BlockCone import PAIR_EVENTS, PERMS, SINGLETONS, check, exceptional_rays, exceptional_value, row_reduce
from IsoclinicGlobal import CONTACTS


MINIMAL_NEGATIVE_SUPPORTS = (
    ("2143", "3412"), ("2143", "1423", "4312"),
    ("2143", "4312", "3421"), ("1423", "3241", "4312"),
    ("3142", "2413", "4312", "3421", "2341"),
)


def inverse(p):
    return tuple(p.index(i) for i in range(4))


def patterns():
    e = tuple(exceptional_value(p, 1) for p in PERMS)
    zeros = tuple(i for i, entry in enumerate(e) if entry == 0)
    block_rows = [tuple(row[i] for i in zeros) for row in SINGLETONS | PAIR_EVENTS]
    check(len(row_reduce(block_rows)[1]) == len(zeros) == 13,
          "The thirteen contact evaluations must be independent")

    index = {p: i for i, p in enumerate(PERMS)}
    exceptional = exceptional_rays()
    orbit = set()
    stabilizer = set()
    for left in PERMS:
        for right in PERMS:
            ri = inverse(right)
            for transpose in (False, True):
                source = (inverse(p) if transpose else p for p in PERMS)
                action = tuple(index[tuple(left[p[ri[j]]] for j in range(4))] for p in source)
                moved = tuple(e[j] for j in action)
                orbit.add(moved)
                if moved == e:
                    stabilizer.add(action)
    check(orbit == exceptional and len(stabilizer) == 24,
          "Expected all 48 exceptional rays and 24 symmetries of the chosen ray")
    names = tuple("".join(str(j+1) for j in p) for p in PERMS)
    axes = tuple(names.index(label) for label in CONTACTS)
    check(set(axes) == set(zeros), "The polynomial axes must label this exceptional zero set")
    for i, p in enumerate(axes):
        check(any(row[0] == int(i < 7) and all(row[q] == int(p == q) for q in axes)
                  for row in SINGLETONS | PAIR_EVENTS), "An ordinary block direction is missing")
    minimal = {
        frozenset(action[names.index(label)] for label in group)
        for action in stabilizer for group in MINIMAL_NEGATIVE_SUPPORTS
    }
    representatives = Counter(
        min(tuple(sorted(action[i] for i in selected)) for action in stabilizer)
        for selected in combinations(zeros, 7)
    )
    check(sum(representatives.values()) == 1716 and len(representatives) == 106,
          "Incorrect count of the seven-contact patterns")
    return representatives, minimal


def main():
    representatives, minimal = patterns()
    remaining = {rep for rep in representatives if any(group.isdisjoint(rep) for group in minimal)}
    check(len(remaining) == 94, "Incorrect number of remaining seven-contact classes")
    print("1,716 choices reduce to 106 classes. Positivity on the entire orthant excludes 12.")
    if sys.argv[1:] in (["--list"], ["--remaining"]):
        for rep, count in sorted(representatives.items()):
            if sys.argv[1:] == ["--remaining"] and rep not in remaining:
                continue
            labels = ["".join(str(j + 1) for j in PERMS[i]) for i in rep]
            print(" ".join(labels), count, "remaining" if rep in remaining else "excluded")


if __name__ == "__main__":
    main()
