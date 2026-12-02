"""Recompute the compact row 76 certificate and measure its source payload."""

from functools import reduce
from math import prod
from pathlib import Path

from FiveChamberData import lean_terms, lean_vector
from HoldenChambers import chamber_generators, polynomial
from HoldenFiveCycles import add, monomials, multiply, scale
from IsoclinicGlobal import require
from SixChamberData import load_inputs, row_data, weights_for
from SparseTermEncoding import codebook, decode, encode, literal_tables, named_table


ROOT = Path(__file__).resolve().parent
ZERO = (0,) * 6


def product(*factors):
    return reduce(multiply, factors, {ZERO: 1})


def evaluate(poly, point):
    return sum(coefficient * prod(x ** k for x, k in zip(point, powers))
               for powers, coefficient in poly.items())


def source_range(filename, start, end):
    source = (ROOT / filename).read_text(encoding="utf-8")
    return source[source.index(start):source.index(end, source.index(start))]


def verify():
    tables, _, records, cases, costs = load_inputs()
    axes, factor, support, factors, combinations = row_data(76, tables, cases)
    require(len(factors) == 1 and factors[0][1] == 1, "Expected one factor in row 76")
    reorder = lambda e: tuple(e[support.index(a)] for a in axes)
    require(factor == {reorder(e): c for e, c in polynomial(factors[0][0], 6).items()},
            "The old factor must match the shared six-axis table")

    donor = tables[5][43][1]
    divisor = dict(named_table("SixChamberFaces", "divisor179"))
    quotient = dict(named_table("SixChamberFaces", "quotient179"))
    require(divisor == donor and quotient == {(0,) * 5: 1}, "Expected the entire five-axis table")
    require(donor == {e[:-1]: c for e, c in factor.items() if e[-1] == 0},
            "Five-axis section 43 must be the last coordinate face of section 76")
    gen = chamber_generators(records, {179: (tuple(records[179][1]), divisor)},
                             axes, None, costs, lambda _: True)
    generators = tuple(gen(i)[0] for i in (9, 103, 179))
    require(generators[2] == {(*e, 0): c for e, c in donor.items()}, "Unexpected face embedding")

    a, b, c, d, e, f = (monomials("abcdef", label) for label in "abcdef")
    require(generators[:2] == (add(b, d, scale(product(a, b, d), -1)),
                               add(c, e, scale(product(a, c, e), -1))),
            "The cost generators must match the two Lean coordinate embeddings")
    one = {ZERO: 1}
    common = product(a, d, e, f, add(one, f))
    weights = (product(common, b, add(one, c, e)),
               product(common, c, add(one, b, d)),
               product(add(one, f), add(one, f)))
    old_left, old_residual, old_weights, _ = weights_for(factor, combinations[0], gen, reorder)
    require(old_left == one, "Expected the unit multiplier")
    for index, weight in zip((9, 103, 179), weights, strict=True):
        require(weight == {p: value for p, value, label in old_weights if label == index},
                f"Weight {index} disagrees with the emitted cone certificate")
    require(weights[2][ZERO] == 1 and gen(179)[1] and gen(179)[2],
            "The five-axis face supplies the strict anchor")

    right = tuple(multiply(w, g) for w, g in zip(weights, generators, strict=True))
    residual = add(factor, *[scale(g, -1) for g in right])
    require(residual == old_residual and all(c > 0 for c in residual.values()),
            "The computed residual has the expected nonnegative coefficients")
    degree = tuple(max(max(p[i] for p in factor),
                       *(max(p[i] for p in w) + max(p[i] for p in g) for w, g in zip(weights, generators)))
                   for i in range(6))
    mass = sum(map(abs, factor.values())) + sum(sum(map(abs, w.values()))*sum(map(abs, g.values()))
                                               for w, g in zip(weights, generators))
    require(degree == (2, 3, 3, 2, 2, 2) and mass == 5572, "Incorrect signed coefficient bounds")
    slots = prod(d+1 for d in degree)
    midpoint, base = 2**13, 2**14
    point = tuple(base ** prod(d+1 for d in degree[:i]) for i in range(6))
    checksum = evaluate(factor, point) - sum(evaluate(w, point)*evaluate(g, point)
                                             for w, g in zip(weights, generators))
    mask = ((base**slots-1)//(base-1))*midpoint
    shifted = checksum + mask
    require(0 <= shifted < base**slots and shifted & mask == mask,
            "The bounded integer sign mask must pass")
    print(f"Verified {len(residual)} residual coefficients and the packed {slots}-slot sign test.")

    old_fields = [lean_terms(p) for p in (factor, old_left, old_residual)]
    old_fields.append("[" + ",\n    ".join(f"⟨⟨{c}, {lean_vector(e)}⟩, {(9,103,179).index(i)}⟩"
                                          for e, c, i in old_weights) + "]")
    old_sizes = tuple(len(s.encode()) for s in old_fields)
    row = source_range("SixChamberStraight2.lean", "private def costMap76_9", "private def costMap78_9")
    face = source_range("SixChamberFaces.lean", "def divisor179", "def divisor180")
    new_size = len((ROOT / "CompactChamber76.lean").read_text(encoding="utf-8").encode())
    general_size = len((ROOT / "CompactChamberCertificate.lean").read_text(encoding="utf-8").encode())
    print(f"Old certificate field bytes {old_sizes}; old row {len(row.encode())}; old face {len(face.encode())}.")
    print(f"Compact row source {new_size} bytes; reusable theorem source {general_size} bytes.")

    packed_tables, _ = literal_tables(ROOT.glob("*.lean"))
    dictionary = codebook(packed_tables)
    for name, p in (("factor", factor), ("multiplier", old_left), ("remainder", residual),
                    ("divisor179", divisor), ("quotient179", quotient)):
        terms = sorted(p.items())
        dims, packed = encode(terms, dictionary)
        require(decode(dims, packed, dictionary) == terms, f"Encoder failed on {name}")
        print(f"{name} raw packed bytes {len(packed)}.")


if __name__ == "__main__":
    verify()
