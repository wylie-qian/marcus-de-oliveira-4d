"""Check the six principal budget certificates using packed integers."""

from math import prod

from CompactPrincipalSigns import coordinates, simplex_vertices
from IsoclinicGlobal import require
from SectionTree import read_sections


ROWS = (0, 3, 7, 9, 40, 44)


def principal_coordinates(chart, y, vertices):
    if len(y) == 3:
        return coordinates(chart, y, vertices)
    a, b = y
    if chart < 2:
        return 1+a+b, (a+b, b) if chart == 0 else (b, a+b)
    i = chart - 2
    denominator = (1+a)*(1+b)
    numerators = list(y)
    numerators[i] = (1+y[i])*denominator
    return denominator, numerators


def split(axes, terms):
    principal = [axes.index(a) for a in range(3) if a in axes]
    other = [j for j in range(6) if j not in principal]
    groups = {}
    for powers, coefficient in terms:
        key = tuple(powers[j] for j in other)
        groups.setdefault(key, []).append((tuple(powers[j] for j in principal), coefficient))
    require((0,)*len(other) in groups, "The strictly positive group is missing")
    return len(principal), groups


def check_sign(terms, chart, n, margin, vertices):
    degree = max(sum(e) for e, _ in terms)
    width = 24 if n == 3 else 16
    first_large_chart = 4 if n == 3 else 2
    sides = tuple(1+degree*(2 if chart == first_large_chart+i else 1) for i in range(n))
    offsets = tuple(prod(sides[:i]) for i in range(n))
    slots = prod(sides)
    bits = width+1

    def value(y, unsigned=False):
        d, x = principal_coordinates(chart, y, vertices)
        return sum((abs(c) if unsigned else c)*d**(degree-sum(e))*prod(v**k for v,k in zip(x,e))
                   for e,c in terms)

    require(value([1]*n, unsigned=True)+margin < 1 << width, "Invalid coefficient bound")
    point = [1 << (bits*i) for i in offsets]
    mask = (((1 << (bits*slots))-1)//((1 << bits)-1)) << width
    shifted = value(point)-margin+mask
    require(shifted >= 0 and (shifted & mask) == mask, "Negative cleared coefficient")


def verify():
    rows = read_sections()[6]
    vertices = simplex_vertices()
    for j in ROWS:
        n, groups = split(*rows[j])
        require(n in (2,3), f"Unexpected principal count on row {j}")
        active = [(terms, int(not any(key))) for key,terms in groups.items()
                  if not any(key) or any(c < 0 for _,c in terms)]
        count = 7 if n == 3 else 4
        for chart in range(count):
            for terms, margin in active:
                check_sign(terms, chart, n, margin, vertices)
        print(f"Row {j}: {len(groups)} groups, {len(active)} checked on each of {count} charts.")


if __name__ == '__main__':
    verify()
