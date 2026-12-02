"""Rebuild the middle Bernstein signs for the two-singleton section."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
import json
from math import lcm, prod

from CompactChamberStraight import degree, mass
from FiveChamberData import HERE, lean_terms, lean_vector
from HoldenFiveCycles import add, divide_exact, monomials, multiply, scale
from HoldenSixTwoSingletons import AXES, generators, scaled_coefficients
from IsoclinicGlobal import require
from SixChamberData import header, load_inputs
from SparseTermEncoding import named_table


ZERO = (0,) * 5
SOURCE = "CompactChamberSingleton.py"
NAMES = (
    "J2", "T1", "T2", "1-a", "a-d", "c-d",
    "delta0", "delta1", "delta2", "delta3", "C0", "C2", "C3",
    "axis-0-3-9-2", "axis-0-3-9-10-2", "axis-0-4-9-10-2",
    "axis-0-3-4-9-2", "axis-0-3-4-9-10-3",
    "five-3-2", "five-3-3", "five-3-4", "five-2-2", "five-2-3", "five-2-4",
)


def render_middle():
    tables, *_ = load_inputs()
    axes, q = tables[6][21]
    require(axes == AXES, "The two-singleton axis order changed")
    stripped = divide_exact(q, monomials("abcdfg", "1 g"))
    rows = scaled_coefficients(stripped)
    gs = generators(q, stripped)
    raw = json.loads((HERE / "six-two-singletons.json").read_text(encoding="utf8"))
    name = "CompactChamberSingletonMiddle"
    lines = header(name, ["CompactChamberTable", "SixTwoSingletonGenerators"],
                   "Computed remainders for the middle Bernstein coefficients.", source=SOURCE)
    lines.extend([
        "open scoped Matrix", "open SectionPolynomial (value)",
        "open SixTwoSingletonData (row)", "open SixTwoSingletonGenerators (generator)",
        "open CompactChamberTable (Certificate constTable)", "",
        "set_option Elab.async false", "set_option maxRecDepth 140000",
        "set_option maxHeartbeats 160000000", "",
    ])
    sizes = []
    for j, entries in enumerate(raw, 1):
        raw_weights = [(NAMES.index(n), tuple(p), Fraction(w)) for n, p, w in entries]
        m = lcm(*(w.denominator for _, _, w in raw_weights))
        w = [Counter() for _ in NAMES]
        for i, p, c in raw_weights:
            w[i][p] += int(m*c)
        p = {e: c for e, c in rows[j].items() if c}
        require(p == dict(named_table("SixTwoSingletonData", f"row{j}")), "A shared Bernstein coefficient changed")
        remainder = add(scale(p, m), *[scale(multiply(g, u), -1) for g, u in zip(map(gs.__getitem__, NAMES), w)])
        require(remainder.get(ZERO, 0) > 0 and all(c >= 0 for c in remainder.values()),
                "The middle remainder must have a positive constant and nonnegative coefficients")
        anchor = remainder[ZERO]
        degrees = tuple(max(degree(p, k), *(degree(g, k)+degree(u, k) for g, u in zip(map(gs.__getitem__, NAMES), w)))
                        for k in range(5))
        bound = m*mass(p) + sum(mass(g)*mass(u) for g, u in zip(map(gs.__getitem__, NAMES), w)) + anchor
        bits = bound.bit_length()
        sizes.append(prod(d+1 for d in degrees)*(bits+1))
        weights = "![" + ",\n   ".join(map(lean_terms, w)) + "]"
        lines.extend([f"private def certificate{j} : Certificate 5 24 :=",
                      f"  ⟨row {j}, constTable {m},\n   {weights},\n   [], {anchor}, " +
                      f"{lean_vector(degrees)}, {bits}⟩", ""])
    lines.extend([
        "private def certificate : Fin 6 → Certificate 5 24 :=",
        "  ![certificate1, certificate2, certificate3, certificate4, certificate5, certificate6]", "",
        "private theorem checked (j : Fin 6) : CompactChamberTable.check generator (fun _ => false)",
        "    (certificate j) = true := by",
        "  fin_cases j <;> decide +kernel", "",
        "/-- Every middle Bernstein row has a positive constant anchor. -/",
        "theorem middle_pos (j : Fin 6) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)",
        "    (h : ∀ i, 0 ≤ (generator i).value x) : 0 < value x (row ⟨j.val+1, by omega⟩) := by",
        "  have hj : (certificate j).sectionTable = row ⟨j.val+1, by omega⟩ := by fin_cases j <;> rfl",
        "  rw [← hj]",
        "  exact CompactChamberTable.section_pos _ _ _ (checked j) x hx h (by simp)", "",
        f"end OMA.MDO4.{name}", "",
    ])
    return name, "\n".join(lines), sizes


def render_section():
    name = "CompactChamberSingleton"
    original = (HERE / "SixTwoSingletonBernstein.lean").read_text(encoding="utf8")
    start = original.index("set_option maxRecDepth 24000 in\nset_option maxHeartbeats 0 in\nprivate theorem middle_checked")
    end = original.index("private def top : Expr 5", start)
    source = original[:start] + original[end:]
    source = "import MDO4.CompactChamberSingletonMiddle\n" + source.replace("SixTwoSingletonBernstein", name)
    source = source.replace("(row certificate certificateDegree stripped boundary divisor17)", "(row stripped divisor17)\n" +
                            "open CompactChamberSingletonMiddle (middle_pos)")
    old_boundary = """  rw [SectionExpression.value_eq_of_check 3 _ (.table boundary) (by decide +kernel) x,
    SectionExpression.value_eq_of_check 3 (.table boundary)
      (.table (liftTable boundaryMap (FiveSectionData.terms 46))) (by decide +kernel) x]"""
    new_boundary = """  rw [SectionExpression.value_eq_of_check 3 _
    (.table (liftTable boundaryMap (FiveSectionData.terms 46))) (by decide +kernel) x]"""
    require(source.count(old_boundary) == 1, "The old duplicate boundary table changed")
    return name, source.replace(old_boundary, new_boundary), []


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write the generated Lean files")
    args = parser.parse_args()
    for name, source, widths in (render_middle(), render_section()):
        p = HERE / f"{name}.lean"
        matches = p.is_file() and p.read_text(encoding="utf8") == source
        if args.write and not matches:
            p.write_text(source, encoding="utf8", newline="\n")
        elif not args.write:
            require(matches, f"Generated source changed: {name}")
        print(f"{name}: {len(source.encode())} bytes; packed widths {widths}")
