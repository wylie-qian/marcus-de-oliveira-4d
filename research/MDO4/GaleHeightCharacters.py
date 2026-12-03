"""Project the quartic onto the sixteen row/column signs of the Fourier chart."""

from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import re

from flint import fmpz_mpoly_ctx

from GaleHeightFactors import factors
from GaleMatchingPolynomial import (
    FOUR_SETS, LINEAR, fourier_basis, linear_value, quartic, quartic_terms, rectangles,
)
from IsoclinicGlobal import require


TAGS = tuple(((i+1) << 2) | (j+1) for i in range(3) for j in range(3))


@lru_cache(None)
def character_index(z_powers):
    result = 0
    for tag, power in zip(TAGS, z_powers):
        if power % 2:
            result ^= tag
    return result


def sign(row, column):
    return (-1)**((row & column).bit_count())


def buckets(poly, start):
    parts = [{} for _ in range(16)]
    for monomial, coefficient in poly.terms():
        powers = tuple(int(v) for v in monomial)
        parts[character_index(powers[start:start+9])][powers] = coefficient
    return tuple(poly.context().from_dict(part) for part in parts)


def key(poly):
    return tuple((tuple(int(v) for v in m), int(c)) for m, c in poly.terms())


def make_rectangles(restricted):
    names = ('b','c','d', *(f'z{i}' for i in range(9)), 't')
    if not restricted:
        names = ('a', *names)
    ctx = fmpz_mpoly_ctx.get(names)
    *coordinates, height = ctx.gens()
    if restricted:
        b, c = coordinates[:2]
        coordinates = [-b-c, *coordinates]
    basis = [v.compose(*coordinates, ctx=ctx) for v in fourier_basis()]
    scores = [sum(row)*height - linear_value(basis, row) for row in LINEAR]
    return coordinates, height, rectangles(scores)


def indexed_terms():
    return [(direction, tuple((FOUR_SETS.index(a), FOUR_SETS.index(b)) for a,b in pairs))
            for direction,pairs in quartic_terms()]


def sorted_pairs(pairs):
    return tuple(sorted(tuple(sorted(pair)) for pair in pairs))


def term_translations():
    """Determine the action before restricting any of the chart coordinates."""
    _, _, rect = make_rectangles(False)
    values = [rect[cut] for cut in FOUR_SETS]
    signed = {key(e*v): (i,e) for i,v in enumerate(values) for e in (1,-1)}
    require(len(signed) == 70, 'distinct signed rectangles')
    parts = [buckets(v, 4) for v in values]
    terms = indexed_terms()
    lookup = {(s,sorted_pairs(pairs)): i for i,(s,pairs) in enumerate(terms)}
    require(len(lookup) == 48, 'distinct signed triples of products')
    actions = []
    cuts = []
    for g in range(16):
        moves = [signed[key(sum(sign(g,h)*p for h,p in enumerate(group)))] for group in parts]
        require(sorted(i for i,_ in moves) == list(range(35)), 'rectangle permutation')
        action = []
        for direction,pairs in terms:
            factors = {moves[a][1]*moves[b][1] for a,b in pairs}
            require(len(factors) == 1, 'three products have a common orientation')
            images = sorted_pairs((moves[a][0], moves[b][0]) for a,b in pairs)
            action.append(lookup[direction,images])
        require(sorted(action) == list(range(48)), 'signed term permutation')
        actions.append(action)
        cuts.append(moves)
    require(all(actions[g^h][i] == actions[g][actions[h][i]] for g in range(16)
                for h in range(16) for i in range(48)), 'row/column character group law')
    return actions, cuts


def orbit_partition(actions):
    unseen = set(range(48))
    result = []
    while unseen:
        i = min(unseen)
        orbit = sorted({a[i] for a in actions})
        require(unseen.issuperset(orbit), 'disjoint orbits')
        result.append(orbit)
        unseen.difference_update(orbit)
    require(sorted(map(len,result)) == [4]*4+[8]*4, 'discriminant orbit lengths')
    return result


def projected_term(products, first):
    x, y, z = (products[(first+i)%3] for i in range(3))
    parts = tuple(zip(*(buckets(poly, 3) for poly in (x-y-z, y, z))))
    cost = sum(len(p)**2+len(q)*len(r) for p,q,r in parts)
    return parts, cost


def sample_codes(reps, actions, cuts):
    """Record which three products give each signed group translate in Lean."""
    terms = indexed_terms()
    orders = tuple(permutations(range(3)))
    codes = []
    for row,first in reps:
        packed = 0
        for g,moves in enumerate(cuts):
            target = actions[g][row]
            pairs = terms[target][1]
            ordered = [tuple(sorted(pair)) for pair in pairs]
            order, signs = [], set()
            for shift in range(3):
                a,b = terms[row][1][(first+shift)%3]
                order.append(ordered.index(tuple(sorted((moves[a][0],moves[b][0])))))
                signs.add(moves[a][1]*moves[b][1])
            require(len(signs) == 1, 'common phase after orienting the representative')
            code = target + 48*(orders.index(tuple(order))+6*(signs.pop() < 0))
            packed |= code << (10*g)
        codes.append(packed)
    return codes


def lean_table(source, name):
    found = re.search(rf'private def {name} : Fin \d+ → ℕ := !\[(.*?)\]', source, re.S)
    require(found is not None, f'Lean table {name}')
    return [int(word.strip(),0) for word in found[1].split(',')]


def verify():
    actions, cuts = term_translations()
    orbits = orbit_partition(actions)
    coordinates, height, rect = make_rectangles(True)
    values = [rect[cut] for cut in FOUR_SETS]
    terms = indexed_terms()
    total, direct_cost, projected_cost = 0, 0, 0
    representatives = []
    for orbit in orbits:
        best = None
        for i in orbit:
            direction, pairs = terms[i]
            products = [values[a]*values[b] for a,b in pairs]
            x, y, z = products
            direct_cost += len(x-y-z)**2+len(y)*len(z)
            for first in range(3):
                pieces, cost = projected_term(products, first)
                if best is None or cost < best[0]:
                    best = (cost, i, first, pieces)
        cost, i, first, pieces = best
        projected_cost += cost
        total += terms[i][0]*len(orbit)*sum(p**2-4*q*r for p,q,r in pieces)
        representatives.append((i,first,len(orbit),cost))
    require(total == quartic(rect), 'projected quartic and all 48 original terms')
    generic = factors(fourier_basis()[0].context())
    k,h,ell,s,_,u = (p.compose(*coordinates,ctx=height.context()) for p in generic)
    require(ell == 0 and total == (h-k*height)*(u-24*height*k*s), 'factored height restriction')
    table = key(total)
    counts = sorted(Counter(m[-1] for m,_ in table).items())
    digest = sha256(repr(table).encode('ascii')).hexdigest()
    codes = sample_codes([(i,first) for i,first,_,_ in representatives], actions, cuts)
    source = Path(__file__).with_name('GaleCharacterQuartic.lean').read_text(encoding='utf8')
    masks = [sum(1 << j for j in range(16) if sign(i,j) < 0) for i in range(16)]
    require(lean_table(source, 'masks') == masks, 'Lean four-bit character table')
    require(lean_table(source, 'sampleCodes') == codes, '128 signed Lean orbit samples')
    print(f'All 16 signed actions and all 48 terms verified. Eight orbit representatives (row, first product, size, cost): {representatives}')
    print(f'Discriminant-product monomial pairs after forming rectangle pairs: {direct_cost:,} direct, {projected_cost:,} projected.')
    print(f'Hyperplane identity in 13 independent variables: height powers and term counts {counts}; SHA-256 {digest}.')


if __name__ == '__main__':
    verify()
