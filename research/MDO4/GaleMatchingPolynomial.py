"""Recover the signed degree-nine matching polynomial from one complementary-minor quartic."""
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations, product
from math import prod

from flint import fmpz_mat, fmpz_mpoly_ctx

from EliminantSections import exact_quotient, normalized_directions, representatives
from HoldenTriples import BLOCKS
from IsoclinicGlobal import BASIS, PERMS, bracket_coordinates, exceptional_value, parity, require
from IsoclinicGlobalClassical import certificate_data
from PairedProjectionObstructions import FOUR_SETS, complement, pairings
from SectionTree import read_sections


MATCHINGS, SIGNS, LINEAR, OBSERVATIONS = bracket_coordinates()
MATCHING = ((0, 1), (2, 3), (4, 7), (5, 6))
SLOT = {m: i for i, m in enumerate(MATCHINGS)}
DIGEST = "1501f220efc17b2e1b5720acd596f22f7db01b6572f3187364e75af352ec002e"


def splits(four):
    a, b, c, d = four
    return (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c)))


def split_key(indices):
    ordered = tuple(sorted(indices))
    return ordered if ordered[0] == 0 else complement(ordered)


@lru_cache(None)
def quartic_terms():
    """List the 48 signed discriminants and their six complementary split indices."""
    terms = []
    for choice in product(range(2), repeat=4):
        selected = tuple(sorted(edge[i] for edge, i in zip(MATCHING, choice)))
        for left, _ in splits(selected):
            cells = tuple((split_key(left + p), split_key(left + q))
                          for p, q in splits(complement(selected)))
            terms.append(((-1)**sum(choice), cells))
    return terms


def quartic(rectangles):
    value = 0
    for sign, cells in quartic_terms():
        x, y, z = (rectangles[a] * rectangles[b] for a, b in cells)
        value += sign * ((x-y-z)**2 - 4*y*z)
    return value


def determinant4(rows):
    return sum(parity(p) * prod(row[j] for row, j in zip(rows, p)) for p in PERMS)


def check_minor_identity():
    """Eight homogeneous four-vectors after reducing the first four columns to I."""
    ctx = fmpz_mpoly_ctx.get(tuple(f't{i}' for i in range(16)))
    variables = ctx.gens()
    points = [tuple(int(i == j) for j in range(4)) for i in range(4)]
    points += [variables[4*i:4*i+4] for i in range(4)]
    minors = {s: determinant4([points[i] for i in s]) for s in combinations(range(8), 4)}
    require(quartic({s: minors[s]*minors[complement(s)] for s in FOUR_SETS}) == 0,
            "The quartic does not vanish on the generic complementary minor products")
    print("Complementary-minor identity verified with 16 independent entries.", flush=True)


def rectangles(values):
    result = {}
    for s in FOUR_SETS:
        cells = [values[SLOT[tuple(sorted(p + q))]] for p in pairings(s) for q in pairings(complement(s))]
        result[s] = cells[1]*cells[2] - cells[0]*cells[3]
    return result


def linear_value(coordinates, row):
    return sum(a * x for a, x in zip(row, coordinates) if a)


def height_coefficients(basis_values):
    """Compute the coefficients of R(t 1 - g) by five evaluations on an affine pencil."""
    values = [linear_value(basis_values, row) for row in LINEAR]
    ones = [sum(row) for row in LINEAR]
    constant = rectangles(ones)
    require(all(v == 0 for v in constant.values()), "The constant score has a nonzero rectangle")
    k = exact_quotient(sum(s*u*v**2 for s, u, v in zip(SIGNS, ones, values)), 2)
    h = exact_quotient(sum(s*v**3 for s, v in zip(SIGNS, values)), 6)
    ell = values[SLOT[MATCHING]]
    # Zero constant-score rectangles give height degree at most one in each rectangle.
    # A discriminant has degree four in the rectangles, so five heights determine it.
    def at(t):
        return quartic(rectangles([t*u-v for u, v in zip(ones, values)]))
    a, plus, minus, two, three = map(at, (0, 1, -1, 2, 3))
    c = exact_quotient(plus + minus - 2*a, 2)
    odd = exact_quotient(plus - minus, 2)
    d = exact_quotient(two - a - 4*c - 2*odd, 6)
    b = odd - d
    require(three == a+3*b+9*c+27*d, "The height-four coefficient is nonzero")
    return k, h, ell, (a, b, c, d)


def signed_polynomial(basis_values):
    k, h, ell, (a, b, c, d) = height_coefficients(basis_values)
    c2 = exact_quotient(c, k)
    c3 = exact_quotient(d, k**2)
    require(c3 == -24*ell, "Unexpected cubic coefficient in the height")
    numerator = k*a + h*b + h**2*c2 + h**3*c3
    q = exact_quotient(numerator, -12*ell)
    require(-12*ell*q == numerator, "Signed matching identity failed")
    return q, ell


def fourier_basis():
    """Coordinates for the block space modulo constants using S4 = F2² ⋊ S3."""
    names = ('v0', 'v1', 'v2', 'v3', *(f'd{i}{j}' for i in range(1, 4) for j in range(1, 4)))
    ctx = fmpz_mpoly_ctx.get(names)
    a, b, c, d, *entries = ctx.gens()
    even = iter((a, b, -a-b))
    odd = iter((c, d, -c-d))
    base = {s: next(even if parity(s) == 1 else odd) for s in permutations((1, 2, 3))}

    def character(i, t):
        return (-1)**((i & t).bit_count())

    values = []
    for p in PERMS:
        t = p[0]
        image = tuple(next(j for j in range(1, 4) if all(
            character(i, p[x] ^ t) == character(j, x) for x in range(4))) for i in range(1, 4))
        values.append(base[image] + sum(character(i, t)*entries[3*(i-1)+j-1] for i, j in enumerate(image, 1)))
    basis = [values[i] for i in BASIS]
    require([linear_value(basis, row) for row in OBSERVATIONS] == values,
            "The Fourier coordinates do not interpolate all permutation scores")
    columns = [tuple(int(i == j) for i in range(13)) for j in range(13)]
    change = fmpz_mat([[1, *(v[m] for m in columns)] for v in basis])
    require(change.det() != 0, "Fourier coordinates and the constant do not span the block space")
    return basis


def section_polynomial(axes):
    ctx = fmpz_mpoly_ctx.get(tuple(f'x{i}' for i in axes))
    g = [ctx.constant(exceptional_value(PERMS[t], 1)) for t in BASIS]
    for x, a in zip(ctx.gens(), axes):
        rows, cols = BLOCKS[a]
        for i, t in enumerate(BASIS):
            if {PERMS[t][r] for r in rows} == set(cols):
                g[i] += x
    q, ell = signed_polynomial(g)
    require(ell == -1 - sum(v for a, v in zip(axes, ctx.gens()) if a in (1, 11, 12)),
            "Selected matching need not be nonzero on the canonical cone")
    return q


def verify():
    check_minor_identity()
    q, _ = signed_polynomial(fourier_basis())
    require(len(q) == 7784 and all(sum(exp) == 9 for exp, _ in q.terms()),
            "Unexpected homogeneity or term count in the universal polynomial")
    print("Exact global height division in 13 independent variables, 7,784 degree-nine terms.", flush=True)

    actions, _, _ = normalized_directions(certificate_data())
    digest = sha256()
    for size, count in enumerate((1, 3, 9, 25, 51, 81, 106)):
        classes = representatives(actions, size)
        require(len(classes) == count, "Wrong number of canonical supports")
        for axes in classes:
            terms = sorted((tuple(map(int, m)), int(c)) for m, c in section_polynomial(axes).terms())
            digest.update((repr((axes, terms)) + "\n").encode("ascii"))
        print(f"{size} axes, {count} complete signed sections.", flush=True)
    require(digest.hexdigest() == DIGEST, "The section coefficients differ from the independent 276 determinants")
    print(f"276 normalized sections, SHA-256 {digest.hexdigest()}.", flush=True)

    counts = []
    for size, rows in read_sections().items():
        n = 0
        for axes, terms in rows:
            q = section_polynomial(axes)
            require(q == q.context().from_dict(dict(terms)), f"Fourier quartic and Lean table differ on {axes}")
            n += len(terms)
        counts.append((len(rows), n))
    require(sum(n for _, n in counts) == 76509, "Unexpected published section term count")
    print(f"All {sum(m for m, _ in counts)} stored Lean tables agree, {counts} rows and terms.", flush=True)


if __name__ == "__main__":
    verify()
