"""Reconstruct the factored four-parameter charts and their eight sign certificates."""

from argparse import ArgumentParser
from collections import defaultdict
from dataclasses import dataclass
from itertools import product
import json
from math import comb, prod
from pathlib import Path

from FiveChamberData import lean_terms, lean_vector
from HoldenSharedSingleton import AXES, exponents
from IsoclinicGlobal import require
from SixPrincipalData import section_terms


HERE = Path(__file__).resolve().parent
ZERO = (0, 0, 0, 0)
ONE = {ZERO: 1}
ORDERS = {(0, 1, 2): "abc", (0, 2, 1): "acb", (1, 0, 2): "bac"}
SHAPES = {"small1": "smallOne", "small2": "smallTwo", "large": "large"}
BRANCHES = {"low": "low", "mid": "middle", "high": "high"}
PAIRS = [e for e in product(range(3), repeat=2) if e != (0, 0)]


def multiply(p, q):
    result = defaultdict(int)
    for a, c in p.items():
        for b, v in q.items():
            result[tuple(i+j for i, j in zip(a, b))] += c*v
    return dict(result)


def expand(factors, powers):
    result = ONE
    for p, k in zip(factors, powers):
        for _ in range(k):
            result = multiply(result, p)
    return result


def scalar_pair(maps, indices, i, branch):
    numerator, denominator = (maps[k] for k in indices)
    tail = 5 if i == 4 else 4
    offset = tuple(int(i >= 4 and j == tail) for j in (4, 5))
    require(all(e[4:] == offset for e in numerator), "Unexpected numerator tail")
    n = {e[:4]: c for e, c in numerator.items()}
    d = {e[:4]: c for e, c in denominator.items() if e[4:] == (0, 0)}
    logistic = i == 4 and branch == "high" or i == 5 and branch != "low"
    recovered = {e+(0, 0): c for e, c in d.items()}
    if logistic:
        recovered.update({e+offset: c for e, c in d.items()})
    require(recovered == denominator, "Unexpected fractional denominator")
    return n, d


def coefficients(q, branch, i, j):
    def weight(bounded, m, degree):
        if bounded and m <= degree:
            return comb(2-m, degree-m)
        return int(m == degree)
    result = {}
    for e, c in q.items():
        w = weight(branch == "high", e[4], i)*weight(branch != "low", e[5], j)
        if w:
            result[e] = c*w
    return result


@dataclass(frozen=True)
class Bound:
    degree: tuple
    mass: int

    def __add__(self, other):
        return Bound(tuple(max(a, b) for a, b in zip(self.degree, other.degree)), self.mass+other.mass)

    def __mul__(self, other):
        return Bound(tuple(a+b for a, b in zip(self.degree, other.degree)), self.mass*other.mass)

    def __pow__(self, k):
        return Bound(tuple(a*k for a in self.degree), self.mass**k)


def from_terms(p):
    return Bound(tuple(max(e[j] for e in p) for j in range(4)), sum(abs(c) for c in p.values()))


UNIT = Bound(ZERO, 1)


class FractionBound:
    def __init__(self, n, d=UNIT):
        self.n = n if isinstance(n, Bound) else Bound(ZERO, n)
        self.d = d

    def __add__(self, other):
        return FractionBound(self.n*other.d+other.n*self.d, self.d*other.d)

    __sub__ = __add__

    def __mul__(self, other):
        return FractionBound(self.n*other.n, self.d*other.d)

    def __truediv__(self, other):
        return FractionBound(self.n*other.d, self.d*other.n)


def formula_bounds(order, shape, branch):
    x, y, w, r = [FractionBound(Bound(tuple(int(i == j) for j in range(4)), 1)) for i in range(4)]
    one, two, three = map(FractionBound, (1, 2, 3))
    den = one+x+y+w
    if shape == "large":
        scale = (one+x)*(one+y+two*w)
        ordered = (one+x, (y+w)/scale, w/scale)
    elif shape == "small1":
        ordered = ((x+y+w)/den, (y+w/two)/den, (w/two)/den)
    else:
        ordered = ((x+y+two*w/three)/den, (x+y/two+two*w/three)/den, (y/two+two*w/three)/den)
    a, b, c = [ordered[order.index(i)] for i in range(3)]
    k, l = a/(one-a*(b+c)), c/(one-c*(a+b))
    if branch == "low":
        return a, b, c, one/(k+r), one, one
    if branch == "mid":
        return a, b, c, (one+r)/(l+k*r), one, (one+r)/(k-l)
    return a, b, c, (one+r)/l, (one+r)/(l*r), (one+r)/(k-l+k*r)


def sign_bounds(q, factors, powers):
    bound = list(map(from_terms, factors))
    signed = {e: [sum((p[0][j]-p[1][j])*a for p, a in zip(powers, e)) for j in range(len(factors))]
              for e in q}
    clearing = [max(0, -min(v[j] for v in signed.values())) for j in range(len(factors))]
    total = Bound(ZERO, 0)
    for e, c in q.items():
        term = Bound(ZERO, abs(c))
        for f, d, t in zip(bound, clearing, signed[e]):
            term = term*f**(d+t)
        total = total+term
    return clearing, total.degree, total.mass.bit_length()


def verify_packed(q, factors, powers, integer):
    """Evaluate the Laurent numerator with one sign bit per mixed-radix coefficient."""
    clearing, degree, width = sign_bounds(q, factors, powers)
    place = [prod(d+1 for d in degree[:j]) for j in range(4)]
    packed = [sum(integer(c) << ((width+1)*sum(k*a for k, a in zip(e, place)))
                  for e, c in p.items()) for p in factors]
    cache = {}
    def power(j, k):
        if (j, k) not in cache:
            cache[j, k] = packed[j]**k
        return cache[j, k]
    value = integer(0)
    for e, c in q.items():
        exps = [d+sum((p[0][j]-p[1][j])*a for p, a in zip(powers, e)) for j, d in enumerate(clearing)]
        require(min(exps) >= 0, "The factor product does not clear a denominator")
        value += c*prod(power(j, k) for j, k in enumerate(exps) if k)
    slots = prod(d+1 for d in degree)
    mask = ((integer(1) << ((width+1)*slots))-1)//((1 << (width+1))-1) << width
    require(value+mask >= 0 and (value+mask) & mask == mask, "Negative polynomial coefficient")


def write_headers(mod, imports, text):
    return [*(f"import MDO4.{m}" for m in imports), "", f"/-! {text} -/", f"namespace OMA.MDO4.{mod}", ""]


def render_tables(q):
    name = "SharedTailTables"
    lines = write_headers(name, ["SharedSingletonTail"], "Sparse tables for the two crossed degrees of section 5.")
    lines += ["open SectionPolynomial (Term)", "open SharedReciprocal (Branch)", "",
              "set_option maxRecDepth 96000", "set_option maxHeartbeats 0", ""]
    for branch in BRANCHES:
        for i, j in product(range(3), repeat=2):
            polynomial = coefficients(q, branch, i, j)
            lines += [f"private def {branch}{i}{j} : List (Term 6) := "+lean_terms(polynomial), ""]
    lines += ["def table (b : Branch) (i j : Fin 3) : List (Term 6) :=", "  match b with"]
    for branch, label in BRANCHES.items():
        matrix = lean_vector(lean_vector(f"{branch}{i}{j}" for j in range(3)) for i in range(3))
        lines += [f"  | .{label} => {matrix} i j"]
    lines += ["", "theorem table_eq (b : Branch) (i j : Fin 3) : table b i j = SharedSingletonTail.coefficient b i j := by",
              "  cases b <;> fin_cases i <;> fin_cases j <;> rfl", "", f"end OMA.MDO4.{name}", ""]
    return name, lines


def matrix(rows):
    return lean_vector(map(lean_vector, rows))


def shape_code(q, powers, clearing):
    """Postorder bits for a factorization that preserves the input monomial order."""
    exponents = [tuple(d+sum(k*(p[0][j]-p[1][j]) for k,p in zip(e,powers))
                       for j,d in enumerate(clearing)) for e in sorted(q)]

    def prefix_masses(rows):
        common = rows[0]
        masses = [sum(common)]
        for row in rows[1:]:
            common = tuple(min(x,y) for x,y in zip(common,row))
            masses.append(sum(common))
        return masses

    def operations(rows):
        n = len(rows)
        if n == 1:
            return [0]
        left = prefix_masses(rows)
        right = prefix_masses(rows[::-1])[::-1]
        mass = left[-1]
        def savings(i):
            cost = (i-1)*(left[i-1]-mass)+(n-i-1)*(right[i]-mass)
            return cost, -abs(2*i-n)
        i = max(range(1,n), key=savings)
        return operations(rows[:i])+operations(rows[i:])+[1]

    return sum(bit << i for i,bit in enumerate(operations(exponents)))


def render_map(idx, order, shape, branch, factors, powers):
    name = f"SharedSingletonMap{idx:02d}"
    m = len(factors)
    tag = f".{ORDERS[tuple(order)]} .{SHAPES[shape]} .{BRANCHES[branch]}"
    bounds = []
    for u, (num, den) in zip(formula_bounds(order, shape, branch), powers):
        n, d = (from_terms(expand(factors, v)) for v in (num, den))
        # All coordinate factors have positive coefficients. Their factored mass is exact.
        bounds.append(u.n*d+u.d*n)
    lines = write_headers(name, ["SharedSingletonChart"], f"Reduced rational coordinates of shared-singleton chart {idx}.")
    lines += ["open SectionPolynomial (Term)", "open SharedParameterSupport (joined)",
              "open SharedSingletonChart (make checkCoordinate)", "",
              "set_option maxRecDepth 96000", "set_option maxHeartbeats 0", "",
              f"def row : Fin {m} → List (Term 4) := "+lean_vector(lean_terms(f) for f in factors),
              f"def chart : LaurentSection.Chart 6 4 {m} := make row",
              "  "+matrix([p[0] for p in powers]), "  "+matrix([p[1] for p in powers]), "",
              "private def box : Fin 6 → Fin 4 → ℕ := "+matrix([v.degree for v in bounds]),
              "private def width : Fin 6 → ℕ := "+lean_vector(v.mass.bit_length() for v in bounds),
              "", f"theorem positive {{x y z}} (h : SharedSingletonCoordinates.Parameters {tag} x y z) :",
              "    ∀ j, 0 < (chart.factor j).value (joined y z) :=",
              "  SharedSingletonChart.positive_factors h row (by decide +kernel)", "",
              f"theorem represents {{x y z}} (h : SharedSingletonCoordinates.Parameters {tag} x y z) (hx : ∀ i, 0 < x i) :",
              f"    LaurentSection.Represents chart (SharedSingletonTail.amplitudes .{BRANCHES[branch]} x (z 0)) (joined y z) :=",
              "  SharedSingletonChart.represents h hx chart (positive h) box width (by",
              "    intro i", "    fin_cases i <;> decide +kernel)", "", f"end OMA.MDO4.{name}", ""]
    return name, lines


def render_sign(idx, order, shape, branch, factors, powers, q):
    name = f"SharedSingletonSign{idx:02d}"
    source = f"SharedSingletonMap{idx:02d}"
    branch_label = BRANCHES[branch]
    sections = [coefficients(q, branch, i, j) for i, j in PAIRS]
    bounds = [sign_bounds(section, factors, powers) for section in sections]
    factored = branch == "mid"
    imports = [source, "SharedTailTables"]+(["LaurentHorner"] if factored else [])
    lines = write_headers(name, imports, f"Eight exact signs of shared-singleton chart {idx}.")
    lines += [f"open {source} (chart)", "open SharedSingletonChart (checkSection powers)", "",
              "set_option maxRecDepth 96000", "set_option maxHeartbeats 0", "set_option Elab.async false", "",
              f"private def clearing : Fin 8 → Fin {len(factors)} → ℕ := "+matrix([x[0] for x in bounds]),
              "private def box : Fin 8 → Fin 4 → ℕ := "+matrix([x[1] for x in bounds]),
              "private def width : Fin 8 → ℕ := "+lean_vector(x[2] for x in bounds),
              f"private def q (k : Fin 8) := SharedTailTables.table .{branch_label} (powers k).1 (powers k).2"]
    if factored:
        shapes = [shape_code(section, powers, bound[0]) for section, bound in zip(sections,bounds)]
        lines += ["private def shape : Fin 8 → ℕ := "+lean_vector(shapes),
                  "private def tree (k : Fin 8) := LaurentHorner.build chart (clearing k) (q k) (shape k)",
                  "private def test (k : Fin 8) := LaurentHorner.checkSign chart (clearing k) (q k) (tree k) (box k) (width k)", ""]
    else:
        lines += ["private def test (k : Fin 8) := checkSection chart (clearing k) (q k) (box k) (width k)", ""]
    check = "LaurentHorner.checkSign" if factored else "checkSection"
    components = ",".join(["by decide +kernel"]*(5 if factored else 4))
    for k in range(8):
        lines += [f"private theorem checked{k} : test {k} = true := by",
                  f"  simp only [test,{check},SectionExpression.checkNonnegativeAtWith,Bool.and_eq_true,decide_eq_true_eq]",
                  f"  exact ⟨{components}⟩", ""]
    proof = ("LaurentHorner.nonneg chart (clearing k) (q k) (tree k)" if factored else
             "SharedSingletonChart.nonneg chart (clearing k) (q k)")
    lines += [f"theorem signs : SharedSingletonChart.Signs .{ORDERS[tuple(order)]} .{SHAPES[shape]} .{branch_label} := by",
              "  intro x y z h hx k", "  have ht : test k = true := by",
              "    fin_cases k", *(f"    · exact checked{i}" for i in range(8)),
              "  rw [← SharedTailTables.table_eq]",
              f"  exact {proof} (box k) (width k) ht",
              f"    (SharedParameterSupport.joined_nonneg h) ({source}.positive h) ({source}.represents h hx)",
              "", f"end OMA.MDO4.{name}", ""]
    return name, lines


def modules(check_signs=False):
    q = section_terms(5, AXES)
    require(max(e[4] for e in q) == max(e[5] for e in q) == 2, "Unexpected crossed degree")
    raw = json.loads((HERE/"shared-singleton-maps.json").read_text())
    data = json.loads((HERE/"shared-singleton-factors.json").read_text())
    maps = [{exponents(e, 10): c for e, c in p} for p in raw["polynomials"]]
    pool = [{tuple(e): c for e, c in entries} for entries in data["factors"]]
    require(all(c > 0 and len(e) == 4 for p in pool for e, c in p.items()), "Invalid positive factor")
    require(len(data["charts"]) == len(raw["charts"]) == 27, "Incomplete chart list")
    integer = int
    if check_signs:
        try:
            from flint import fmpz
            integer = fmpz
        except ImportError:
            pass
    yield render_tables(q)
    for idx, ((order, shape, branch, src), (ids, powers)) in enumerate(zip(raw["charts"], data["charts"])):
        factors = [pool[i] for i in ids]
        require(len(powers) == 6 and all(len(p) == 2 and all(
            len(v) == len(ids) and all(isinstance(e, int) and e >= 0 for e in v) for v in p) for p in powers),
            "Invalid factor powers")
        for i, pair in enumerate(powers):
            require(tuple(expand(factors, v) for v in pair) == scalar_pair(maps, src[i], i, branch),
                    "Factored and stored coordinate maps differ")
        if check_signs:
            for i, j in PAIRS:
                verify_packed(coefficients(q, branch, i, j), factors, powers, integer)
            print(f"Chart {idx}: eight exact coefficient signs.", flush=True)
        yield render_map(idx, order, shape, branch, factors, powers)
        yield render_sign(idx, order, shape, branch, factors, powers, q)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--check-signs", action="store_true", help="also replay the 216 packed signs")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    for name, lines in modules(args.check_signs):
        (args.output/(name+".lean")).write_text("\n".join(lines), encoding="utf-8")
