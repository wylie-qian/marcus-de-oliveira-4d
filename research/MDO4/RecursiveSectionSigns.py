"""Replay recursive section-sign certificates with integer and rational arithmetic."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import json
from math import prod
from pathlib import Path
import re

from CompactSupportCover import canonical, data, require
from HoldenChambers import chamber_generators, check_chambers, verify_identity
from HoldenFourAxes import multinomial_terms
from HoldenSubface import multiply, polynomial
from HoldenTriples import BLOCKS
from IsoclinicGlobal import BASIS, PERMS, bracket_coordinates, exceptional_value
from PairedProjectionObstructions import FOUR_SETS, complement, pairings
from SectionTree import read_sections


HERE = Path(__file__).resolve().parent
ACTIONS, SIX_AXES, _ = data()
SIX_ROWS = {tuple(sorted(axes)): j for j, axes in enumerate(SIX_AXES)}
DEGREE = 9
ARCHIVES = {
    "HoldenChambers": (9,17,45,58,62,85),
    "HoldenChambersCrossed": (54,),
    "HoldenChambersDisjoint": (57,),
    "HoldenChambersExtra": (61,75),
}
ARCHIVE_KINDS = (
    "factor", "star", "square", "cost", "product", "shrink", "rescaled",
    "merged_DCF", "fractional_DFF", "shifted_CCF", "two_DCF", "CFF", "shifted_DFF",
)
FIVE_SEEDS = (0,4,7,18,19,25,37,71)
ORDINARY_GAP = (0,4,7,8,21,22,26,35,41,42,72)


def representatives(size):
    return sorted({canonical(axes, ACTIONS) for axes in combinations(range(13), size)})


def decode_support(mask):
    require(type(mask) is int and 0 < mask < 2**13, "Invalid axis set")
    return tuple(i for i in range(13) if mask >> i & 1)


def encode_support(axes):
    return sum(1 << i for i in axes)


def compact(data):
    return json.dumps(data,separators=(",",":"))


def decode_powers(code, length, base):
    require(type(code) is int and 0 <= code < base**length, "Invalid exponent code")
    return tuple((code // base**i) % base for i in range(length))


def add_scaled(target, source, coefficient, shift=None):
    for m, c in source.items():
        k = m if shift is None else tuple(i+j for i,j in zip(m,shift))
        value = target.get(k, 0) + coefficient * c
        if value:
            target[k] = value
        else:
            target.pop(k, None)


def ordered(powers):
    return sum(powers), powers


def quotient(dividend, divisor):
    """Return the exact integer quotient, when it exists."""
    require(bool(divisor), "Zero divisor polynomial")
    if len(divisor) == 1:
        top, c = next(iter(divisor.items()))
        if any(v % c or any(i < j for i,j in zip(m,top)) for m,v in dividend.items()):
            return None
        return {tuple(i-j for i,j in zip(m,top)): v//c for m,v in dividend.items()}
    top = max(divisor, key=ordered)
    pending = dividend.copy()
    result = {}
    while pending:
        lead = max(pending, key=ordered)
        shift = tuple(i-j for i,j in zip(lead,top))
        value, rem = divmod(pending[lead], divisor[top])
        if rem or min(shift, default=0) < 0:
            return None
        result[shift] = value
        add_scaled(pending, divisor, -value, shift)
    return result


def exact(dividend, divisor):
    answer = quotient(dividend, divisor)
    require(answer is not None, "Inexact integer division")
    return answer


def normalize_order(terms, axes, order):
    return {tuple(e[axes.index(i)] for i in order): c for e,c in terms}


def lift(p, source, target):
    projection = tuple(source.index(i) if i in source else None for i in target)
    return {tuple(m[i] if i is not None else 0 for i in projection): c for m,c in p.items()}


def full_support(p):
    return all(any(m[i] for m in p) for i in range(len(next(iter(p)))))


class Sparse(dict):
    """Small exact polynomial ring for the three omitted six-axis tables."""

    def constant(self, value):
        return Sparse({(0,) * self.dimension: value} if value else {})

    def coerce(self, other):
        return self.constant(other) if type(other) is int else other

    def __add__(self, other):
        out = Sparse(self)
        add_scaled(out, self.coerce(other), 1)
        return out

    __radd__ = __add__

    def __neg__(self):
        return Sparse({m:-c for m,c in self.items()})

    def __sub__(self, other):
        return self + -self.coerce(other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        return Sparse(multiply(self, self.coerce(other)))

    __rmul__ = __mul__

    def __pow__(self, power):
        return prod((self for _ in range(power)), start=self.constant(1))

    def divide(self, other):
        return Sparse(exact(self, self.coerce(other)))


def omitted_six_axis_section(axes):
    """Specialize the global complementary-minor quartic exactly."""
    Sparse.dimension = 6
    matchings, signs, linear, _ = bracket_coordinates()
    slot = {m: i for i,m in enumerate(matchings)}
    fixed = ((0,1),(2,3),(4,7),(5,6))
    basis = []
    for i in BASIS:
        coeffs = {(0,)*6: exceptional_value(PERMS[i], 1)}
        for j, a in enumerate(axes):
            rows, columns = BLOCKS[a]
            if {PERMS[i][r] for r in rows} == set(columns):
                coeffs[tuple(int(k == j) for k in range(6))] = 1
        basis.append(Sparse({m:c for m,c in coeffs.items() if c}))
    ones = [sum(row) for row in linear]
    values = [sum(c*x for c,x in zip(row,basis) if c) for row in linear]
    k = sum(s*u*v**2 for s,u,v in zip(signs,ones,values) if s*u).divide(2)
    h = sum(s*v**3 for s,v in zip(signs,values) if s).divide(6)
    ell = values[slot[fixed]]

    def split(four):
        a,b,c,d = four
        return (((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c)))

    def key(four):
        four = tuple(sorted(four))
        return four if four[0] == 0 else complement(four)

    def quartic(t):
        observations = [t*u-v for u,v in zip(ones,values)]
        r = {}
        for four in FOUR_SETS:
            a,b,c,d = (observations[slot[tuple(sorted(p+q))]]
                       for p in pairings(four) for q in pairings(complement(four)))
            r[four] = b*c - a*d
        total = Sparse()
        for choice in product(range(2), repeat=4):
            selected = tuple(sorted(pair[i] for pair,i in zip(fixed,choice)))
            for left,_ in split(selected):
                x,y,z = (r[key(left+p)] * r[key(left+q)] for p,q in split(complement(selected)))
                total += (-1)**sum(choice) * ((x-y-z)**2 - 4*y*z)
        return total

    a, p, m, w, u = map(quartic, (0,1,-1,2,3))
    c = (p + m - 2*a).divide(2)
    odd = (p - m).divide(2)
    d = (w - a - 4*c - 2*odd).divide(6)
    b = odd-d
    require(u == a+3*b+9*c+27*d, "Height interpolation failed")
    c2, c3 = c.divide(k), d.divide(k**2)
    require(c3 == -24*ell, "Unexpected cubic term")
    return dict((k*a+h*b+h**2*c2+h**3*c3).divide(-12*ell))


def section_tables():
    """Check all common restrictions and generate the three omitted tables."""
    source = read_sections()
    sections = {tuple(sorted(a)): normalize_order(p,a,tuple(sorted(a))) for a,p in source[6]}
    missing = set(representatives(6))-sections.keys()
    require(len(missing) == 3, "Unexpected omitted sections")
    for axes in sorted(missing):
        sections[axes] = omitted_six_axis_section(axes)
    for axes, p in list(sections.items()):
        supports = {m: frozenset(i for i,k in enumerate(m) if k) for m in p}
        for size in range(6):
            for removed in combinations(range(6), size):
                positions = set(removed)
                face = tuple(axes[i] for i in removed)
                action, rep = to_representative(face)
                indices = tuple(next(i for i in positions if action[axes[i]] == t) for t in rep)
                q = {tuple(m[i] for i in indices): c for m,c in p.items()
                     if supports[m] <= positions}
                require(sections.setdefault(rep,q) == q, "Inconsistent physical restriction")
    require(len(sections) == 276 and all(p.get((0,)*len(a)) == 1 for a,p in sections.items()),
            "Unexpected section normalization or support count")
    for size in (4,5):
        for a,p in source[size]:
            k = tuple(sorted(a))
            require(normalize_order(p,a,k) == sections[k], "The lower source differs from its restriction")
    return sections


@lru_cache(None)
def to_representative(face):
    return min(((a, tuple(sorted(a[i] for i in face))) for a in ACTIONS), key=lambda a:a[1])


@lru_cache(None)
def to_face(face):
    rep = canonical(face,ACTIONS)
    return rep, next(tuple(a[i] for i in rep) for a in ACTIONS if {a[i] for i in rep} == set(face))


def evaluate(p, values):
    return sum(c * prod(x**k for x,k in zip(values,m)) for m,c in p.items())


def perfect_power(p):
    """Extract a normalized power using the coefficient at each lowest discrepancy."""
    degree = max(map(sum,p))
    one = {(0,)*len(next(iter(p))): 1}
    for power in range(degree,1,-1):
        if degree % power:
            continue
        f = one.copy()
        while True:
            image = one
            for _ in range(power):
                image = multiply(image,f)
            residual = p.copy()
            add_scaled(residual,image,-1)
            if not residual:
                return f,power
            m = min(residual,key=ordered)
            c,r = divmod(residual[m],power)
            if not sum(m) or sum(m)*power > degree or r:
                break
            f[m] = f.get(m,0)+c
    return p,1


def factor_sections(sections, splits):
    """Recover all certificate factors by proper-face divisions and the small splits."""
    factors = {}
    for axes in sorted(sections, key=lambda a:(len(a),a)):
        one = {(0,)*len(axes): 1}
        residual = sections[axes]
        result = []
        values = (2,3,5,7,11,13)[:len(axes)]
        for size in range(1,len(axes)):
            for face in combinations(axes,size):
                rep, image = to_face(face)
                for f,_ in factors[rep]:
                    if not full_support(f):
                        continue
                    p = lift(f,image,axes)
                    sample = evaluate(p,values)
                    count = 0
                    while residual != one:
                        val = evaluate(residual,values)
                        if (sample and val % sample) or (not sample and val):
                            break
                        q = quotient(residual,p)
                        if q is None:
                            break
                        residual = q
                        count += 1
                    if count:
                        result.append((p,count))
        if axes in splits:
            p = splits[axes]
            require(full_support(p) and p.get((0,)*len(axes)) == 1, "Invalid additional divisor")
            residual = exact(residual,p)
            require(residual != one, "Unnecessary additional split")
            result.append((p,1))
        if residual != one:
            require(full_support(residual), "A quotient has residual proper-face support")
            result.append(perfect_power(residual))
        normalized = tuple(sorted(result,key=lambda f:(max(map(sum,f[0])),sorted(f[0].items()))))
        rebuilt = one
        for f,n in normalized:
            require(f.get((0,)*len(axes)) == 1, "Wrong factor orientation")
            for _ in range(n):
                rebuilt = multiply(rebuilt,f)
        require(rebuilt == sections[axes], "Wrong factor product")
        factors[axes] = normalized
    return factors


def selected_factor(factors, face, code):
    rep, image = to_face(face)
    fs = factors[rep]
    powers = decode_powers(code,len(fs),4)
    require(any(powers) and all(n <= m for n,(_,m) in zip(powers,fs)), "Invalid divisor selection")
    p = {(0,)*len(face): 1}
    for n,(f,_) in zip(powers,fs):
        for _ in range(n):
            p = multiply(p,lift(f,image,face))
    return rep,p


def select_factor(factors, face, p):
    """Convert a stored exact divisor to its reconstructed factor indices."""
    rep,image = to_face(face)
    code = 0
    for i,(f,n) in enumerate(factors[rep]):
        lifted = lift(f,image,face)
        for _ in range(n):
            q = quotient(p,lifted)
            if q is None:
                break
            p = q
            code += 4**i
    require(p == {(0,)*len(face):1} and code > 0, "An archived divisor does not split")
    return code


def packed_value(p):
    """Evaluate at the eight-bit base with row axes in decreasing place order."""
    total = 0
    for m,c in p.items():
        address = 0
        for e in m:
            require(0 <= e < 4, "Packed quotient exponent outside the radix")
            address = 4*address+e
        total += c << (8*address)
    return total


def packed_digits(n, size):
    p = {}
    for address in range(4**size):
        if not n:
            break
        c = (n+128)%256-128
        n = (n-c)//256
        if c:
            m = tuple(reversed(decode_powers(address,size,4)))
            p[m] = c
    require(n == 0, "Packed quotient overflow")
    return p


def verify_packed_quotients(sections, factors):
    """Replay the compact quotient candidate on every used factor in order."""
    count = maximum = 0
    for axes, p in sections.items():
        ordered_factors = [f for f,n in factors[axes] for _ in range(n)]
        for f in ordered_factors[:-1]:
            numerator, denominator = packed_value(p), packed_value(f)
            require(denominator != 0, "Zero packed divisor")
            q, remainder = divmod(numerator,denominator)
            h = packed_digits(q,len(axes))
            require(remainder == 0 and multiply(f,h) == p, "Wrong packed quotient")
            count += 1
            maximum = max(maximum,max(map(abs,h.values())))
            p = h
        if ordered_factors:
            require(p == ordered_factors[-1], "Wrong final packed factor")
    return count,maximum


def principal_slack(p, axes, a, degree=DEGREE):
    other = tuple(i for i,b in enumerate(axes) if b < 3 and b != a)
    require(a in axes and a < 3 and other, "Invalid principal substitution")
    i = axes.index(a)
    result = Counter()
    for m,c in p.items():
        for k,v in multinomial_terms(degree-sum(m[j] for j in other),len(other)+1):
            e = list(m)+[k[0]]
            e[i] += sum(k[1:])
            for j,d in zip(other,k[1:]):
                e[j] += d
            result[tuple(e)] += c*v
    return result


class Signs:
    """Check complete rows with declared strictly positive proper-face sections."""

    labels = ((0,3,9), (0,9,10), (9,3,4), (3,9,11))
    kinds = ("p","d","f","c","g")
    orbits = [set() for _ in range(5)]
    for j, t in enumerate(labels, 1):
        for act in ACTIONS:
            i,k,l = act[t[0]],act[t[1]],act[t[2]]
            orbits[j].add((i,*sorted((k,l))))

    def __init__(self, factors, products=()):
        self.factors = factors
        self.products = products

    @lru_cache(None)
    def generator(self, axes, code):
        if code < 0:
            mask, exponents = divmod(-1-code, 4**DEGREE)
            face = decode_support(mask)
            require(set(face) < set(axes), "Expected a proper physical face")
            rep,p = selected_factor(self.factors,face,exponents)
            return lift(p,face,axes), True, frozenset((rep,))
        if code >= 5*16**3:
            number = code-5*16**3
            require(number < len(self.products), "Invalid product guard")
            left,right = self.products[number]
            require(left < code and right < code, "Cyclic product registry")
            p, hp, first = self.generator(axes,left)
            q, hq, second = self.generator(axes,right)
            return multiply(p,q), hp and hq, first | second
        kind, rem = divmod(code, 16**3)
        a,b,c = rem//256, (rem//16)%16, rem%16
        zero = (0,)*len(axes)

        def mono(*xs):
            return tuple(xs.count(i) for i in axes)

        require(0 <= kind < len(self.kinds), "Invalid cost guard")
        if kind == 0:
            other = (b,) if c == 15 else (b,c)
            require(len(set((a,*other))) == 1+len(other) and set((a,*other)) <= set(axes)
                    and max((a,*other)) < 3, "Invalid principal slack")
            return {zero:1, **{mono(a,k):-1 for k in other}}, True, frozenset()
        require({a,b,c} <= set(axes) and (a,b,c) in self.orbits[kind], "Incorrect cost orbit")
        p = {mono(b):1, mono(c):1, mono(a,b,c):-1}
        if kind != 1:
            p.update({zero:1, mono(a):1, mono(b,c):1})
        return p, kind != 1, frozenset()

    def row(self, mask, steps):
        axes = decode_support(mask)
        fs = self.factors[axes]
        zero = (0,)*len(axes)
        depends = set()
        require(len(steps) == len(fs), "Every factor needs a sign proof")
        for (f,_), step in zip(fs,steps):
            if step == 0:
                require(min(f.values()) >= 0, "Negative coefficient in a direct sign check")
                continue
            kind, evidence = step
            if kind == 1:
                h = principal_slack(f,axes,evidence)
                require(min(h.values()) >= 0 and h[zero+(DEGREE,)] > 0, "Invalid slack sign")
                continue
            if kind == 2:
                p, strict, faces = self.generator(axes,evidence)
                require(p == f and strict, "Invalid equality to a positive guard")
                depends.update(faces)
                continue
            require(kind == 3, "Invalid proof step")
            remainder = f.copy()
            anchor = False
            for record in evidence:
                require(2 <= len(record) <= 4, "Invalid cone weight")
                guard, code, n, d = tuple((record+[1,1])[:4])
                require(type(n) is int and type(d) is int and n > 0 and d > 0, "Invalid rational coefficient")
                shift = decode_powers(code,len(axes),4)
                p, strict, faces = self.generator(axes,guard)
                depends.update(faces)
                anchor |= strict and shift == zero
                add_scaled(remainder,p,-Fraction(n,d),shift)
            require(all(c >= 0 for c in remainder.values()) and
                    (anchor or remainder.get(zero,0) > 0), "Negative remainder or missing strict anchor")
        return axes, frozenset(depends)


@lru_cache(None)
def proper_faces(axes):
    return {canonical(f,ACTIONS) for k in range(len(axes)) for f in combinations(axes,k)}


def closure(steps, seeds=(), *, restriction=True):
    known = {(), *seeds}
    if restriction:
        known.update(set().union(*(proper_faces(a) for a in seeds)))
    while True:
        new = {axes for axes, prereqs in steps if prereqs <= known} - known
        if not new:
            return known
        known.update(new)
        if restriction:
            known.update(set().union(*(proper_faces(a) for a in new)))


def normalize_archive(archive, row, factors):
    """Compile one existing chamber proof without transmitting polynomial tables."""
    axes, raw, branches = row
    axes = tuple(axes)
    used = []
    refs = {}

    @lru_cache(None)
    def guide(i):
        name,*args = archive["generators"][i]
        if name == "factor":
            face,terms = args
            args = [encode_support(face),select_factor(factors,tuple(face),polynomial(terms,len(face)))]
        elif name == "product":
            args = list(map(guide,args))
        elif name in ("rescaled","shrink"):
            args[0] = guide(args[0])
        item = [ARCHIVE_KINDS.index(name),*args]
        key = compact(item)
        if key not in refs:
            refs[key] = len(used)
            used.append(item)
        return refs[key]

    raw_factors = [[select_factor(factors,axes,polynomial(p,len(axes))),n] for p,n in raw]
    chambers = []
    for op, pieces in branches:
        terms = []
        for combo in pieces:
            group = []
            for i,p,n,d in combo:
                item = [guide(i) if i >= 0 else i,p,n,d]
                while len(item) > 2 and item[-1] == 1:
                    item.pop()
                group.append(item)
            terms.append(group)
        chambers.append([op,terms])
    return [encode_support(axes),raw_factors,used,chambers]


def archive_programs(factors):
    programs = []
    for file, ids in ARCHIVES.items():
        source = json.loads((HERE/(file+".json")).read_text(encoding="ascii"))
        for row in source["cases"]:
            if SIX_ROWS.get(tuple(row[0])) in ids:
                programs.append(normalize_archive(source,row,factors))
    return programs


def verify_archive(program, sections, factors, signed_lower):
    axes_code, raw, used, branches = program
    axes = decode_support(axes_code)
    fs = [(selected_factor(factors,axes,code)[1], n) for code,n in raw]
    q = {(0,)*len(axes):1}
    for f,n in fs:
        require(type(n) is int and n > 0, "Invalid chamber factor multiplicity")
        for _ in range(n):
            q = multiply(q,f)
    require(q == sections[axes], "Incorrect chamber factor product")
    records = []
    slice_factors = {}
    for i,(k,*args) in enumerate(used):
        require(type(k) is int and 0 <= k < len(ARCHIVE_KINDS), "Invalid chamber generator label")
        name = ARCHIVE_KINDS[k]
        if name == "factor":
            mask,code = args
            face = decode_support(mask)
            slice_factors[i] = face,selected_factor(factors,face,code)[1]
        records.append([name,*args])
    cost_orbits = {name:{tuple(g[i] for i in t) for g in ACTIONS}
                   for name,t in zip(("DCF","DFF","CCF","CFF"),Signs.labels)}
    prerequisites = set()

    def proved(face):
        k = canonical(face,ACTIONS)
        prerequisites.add(k)
        return k in signed_lower

    check_chambers(axes,[op for op,_ in branches])
    for op, pieces in branches:
        require(len(fs) == len(pieces), "Incomplete chamber factors")
        generator = chamber_generators(records,slice_factors,axes,op,cost_orbits,proved)
        for (f,_), piece in zip(fs,pieces):
            verify_identity(f,[(w+[1,1])[:4] for w in piece],axes,op,generator)
    return axes,frozenset(prerequisites)


def verify(archive_file=None, export_file=None):
    filename = HERE / "recursive-section-signs.json"
    certificate = json.loads(filename.read_text(encoding="ascii"))
    splits = {}
    for mask, terms in certificate["splits"]:
        a = decode_support(mask)
        p = {decode_powers(code,len(a),4): c for code,c in terms}
        require(a not in splits and len(p) == len(terms) and
                all(type(c) is int and c and sum(m) <= DEGREE for m,c in p.items()), "Invalid split table")
        splits[a] = p
    require(len(splits) == 16, "Unexpected factor-split table")
    sections = section_tables()
    factors = factor_sections(sections,splits)
    quotient_count, largest_coefficient = verify_packed_quotients(sections,factors)
    require((quotient_count,largest_coefficient) == (755,32), "Unexpected packed quotient scan")
    checker = Signs(factors,certificate["products"])
    direct = [checker.row(mask,proof) for mask,proof in certificate["recursive"]]
    conditional = [checker.row(mask,proof) for mask,proof in certificate["conditional"]]
    five_axes = [tuple(sorted(a)) for a,_ in read_sections()[5]]
    lower_seeds = set(five_axes)
    lower_seeds.update(a for a in factors if len(a) <= 4)
    oldest = closure(direct, restriction=False)
    require(len({a for a in oldest if len(a) == 6}) == 39, "Incomplete original-coordinate recursion")
    automatic = closure(direct+conditional)
    all_known = closure(direct+conditional,lower_seeds)
    original = {a for a in all_known if len(a) == 6}
    targets = {a for a,_ in direct+conditional if len(a) == 6}
    require(original == targets and len(original) == 67, "Incomplete original-coordinate replay")
    programs = (json.loads(archive_file.read_text(encoding="ascii")) if archive_file is not None
                else archive_programs(factors))
    packed = compact(programs)
    branches = [verify_archive(p,sections,factors,lower_seeds) for p in json.loads(packed)]
    require({SIX_ROWS[a] for a,_ in branches} == {j for ids in ARCHIVES.values() for j in ids}
            and len(branches) == 10, "Incomplete chamber replay")
    seed_basis = {five_axes[j] for j in FIVE_SEEDS}
    signed = {a for a in closure(direct+conditional+branches,seed_basis) if len(a) == 6}
    require(signed == original | {a for a,_ in branches} and len(signed) == 77, "Insufficient seed closure")
    signed_ids = {SIX_ROWS[a] for a in signed if a in SIX_ROWS}
    dispatcher = (HERE/"RectangleRemainderSigns.lean").read_text(encoding="utf8")
    ordinary = {int(i) for line in re.findall(r"^private def group\d+.*?\{([^}]*)\}",dispatcher,re.M)
                for i in re.findall(r"\d+",line)}
    require(len(ordinary) == 73 and tuple(sorted(ordinary-signed_ids)) == ORDINARY_GAP,
            "Unexpected ordinary dispatcher gap")
    if export_file is not None:
        export_file.write_text(packed,encoding="ascii",newline="\n")
    print(f"276 sections, {len(splits)} additional splits and {len(signed)} exact six-axis signs")
    print(f"{quotient_count} exact packed divisions, maximum intermediate coefficient {largest_coefficient}")
    print(f"{len(filename.read_bytes()):,} original-coordinate data bytes, {len(packed):,} normalized archive bytes")
    print("Strict-positive rows:", sorted(signed_ids))
    print("Pure supports:", sorted(signed-SIX_ROWS.keys()))
    print("Strict-positive rows without lower seeds:", sorted(SIX_ROWS[a] for a in automatic if a in SIX_ROWS))
    print("Five-axis input rows:", list(FIVE_SEEDS))
    print("Ordinary dispatcher gap:", list(ORDINARY_GAP))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--archive",type=Path,help="replay a previously normalized archive without its source tables")
    parser.add_argument("--export-archive",type=Path,help="write the normalized archive after exact verification")
    args = parser.parse_args()
    verify(args.archive,args.export_archive)
