"""Check which closed four-contact sets share a row-column assignment."""
from collections import Counter
from itertools import combinations, product

from BlockCone import PERMS, PAIR_EVENTS, SINGLETONS, exceptional_rays, zero_mask


def shared_assignment(contacts):
    return max(max(Counter(s[i] for s in contacts).values()) for i in range(4))


def two_assignment_slot(contacts):
    return (any(len({s[i] for s in contacts}) <= 2 for i in range(4)) or
            any(len({s.index(j) for s in contacts}) <= 2 for j in range(4)))


def verify():
    all_points = (1 << len(PERMS)) - 1
    rays = SINGLETONS | PAIR_EVENTS | exceptional_rays()
    masks = tuple(zero_mask(ray, range(len(PERMS))) for ray in rays)
    contacts = set()
    for choice in combinations(range(len(PERMS)), 4):
        required = sum(1 << i for i in choice)
        closure = all_points
        for mask in masks:
            if mask & required == required:
                closure &= mask
        if closure == required:
            contacts.add(tuple(PERMS[i] for i in choice))

    counts = Counter(map(shared_assignment, contacts))
    orbits = Counter()
    extra_zero_sets = extra_zero_orbits = 0
    while contacts:
        representative = min(contacts)
        orbit = {tuple(sorted(tuple(a[s[b[i]]] for i in range(4)) for s in representative))
                 for a, b in product(PERMS, repeat=2)}
        if not orbit <= contacts:
            raise ValueError("Incomplete row-column relabeling orbit")
        contacts.difference_update(orbit)
        multiplicity = shared_assignment(representative)
        orbits[multiplicity] += 1
        if multiplicity < 3 and two_assignment_slot(representative):
            extra_zero_sets += len(orbit)
            extra_zero_orbits += 1

    if counts != {1: 6, 2: 5514, 3: 4128, 4: 144} or orbits != {1: 1, 2: 24, 3: 10, 4: 1}:
        raise ValueError("Incorrect four-contact classifications")
    if (extra_zero_sets, extra_zero_orbits) != (3474, 15):
        raise ValueError("Incorrect two-assignment slot classification")
    print("Four-contact classification: 9,792 closed sets in 36 row-column orbits. "
          "4,272 sets in 11 orbits share an assignment among at least three contacts.")
    print("The zero-height reduction covers another 3,474 contact patterns in 15 orbits.")


if __name__ == "__main__":
    verify()
