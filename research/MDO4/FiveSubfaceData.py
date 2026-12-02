"""Render the positive proper-face combinations as reproducible Lean certificates."""

import argparse
from collections import Counter
import json
from math import lcm
from pathlib import Path

from EliminantSections import normalized_directions, representatives, section
from FiveFactorData import physical_actions, term_list
from HigherSectionData import FIVE_CYCLE_AXES, lean_vector
from HoldenFiveCycles import divide_exact
from HoldenSubface import embed, exponents, multiply, polynomial
from IsoclinicGlobal import require
from IsoclinicGlobalClassical import certificate_data


HERE = Path(__file__).resolve().parent
GROUPS = ("First", "Second", "Third", "Fourth")


def lower_tables(max_size=5):
    data = certificate_data()
    actions, vectors, matrices = normalized_directions(data)
    tables = {}
    for n in range(3, max_size + 1):
        rows = []
        for axes in representatives(actions, n):
            if any({a[i] for i in axes} <= FIVE_CYCLE_AXES for a in actions):
                continue
            q = section(axes, vectors, matrices, data[3])
            rows.append((axes, {tuple(map(int, e)): int(c) for e, c in q.terms()}))
        tables[n] = rows
    require([len(tables[n]) for n in (3, 4, 5)] == [16, 40, 73], "Residual tables")
    return tables


def generators(records):
    result = []
    for kind, a, b in records:
        if kind == "star":
            axes = tuple(sorted([a] + b))
            f = {tuple(int(i in (a, j)) for i in axes): -1 for j in b}
            f[(0,) * len(axes)] = 1
        elif kind == "factor":
            axes = tuple(a)
            f = polynomial(b, len(axes))
        elif kind == "product":
            left, p = result[a]
            right, q = result[b]
            axes = tuple(sorted(set(left) | set(right)))
            f = multiply(embed(p, left, axes), embed(q, right, axes))
        else:
            raise ValueError(kind)
        result.append((axes, f))
    return result


def degree(poly):
    return max(max(e) for e in poly)


def face_data(high, small, f, tables, actions):
    n = len(small)
    for r, action in enumerate(actions):
        for j, (axes, q) in enumerate(tables[n]):
            reordered = tuple(action[i] for i in axes)
            if set(reordered) == set(small):
                positions = [high.index(i) for i in reordered]
                low = {tuple(e[small.index(i)] for i in reordered): c for e, c in f.items()}
                return n, j, r, positions, low, divide_exact(q, low)
    raise ValueError(f"Missing face of {high}: {small}")


def decompose(f, multipliers, high, gs):
    scale = lcm(*(v for _, _, _, v in multipliers))
    zero = (0,) * len(high)
    remainder = Counter({e: scale * c for e, c in f.items()})
    pieces = []
    for i, shift, u, v in multipliers:
        coefficient = u * (scale // v)
        shift = exponents(shift, len(high))
        small, p = gs[i]
        for e, c in embed(p, small, high).items():
            remainder[tuple(x+y for x, y in zip(shift, e))] -= coefficient * c
        pieces.append((coefficient, shift, i))
    require(all(c >= 0 for c in remainder.values()), "Negative residual coefficient")
    if remainder[zero] > 0:
        anchor_weight, anchor = remainder.pop(zero), -1
    else:
        index = next(i for i, (_, e, _) in enumerate(pieces) if e == zero)
        anchor_weight, _, anchor = pieces.pop(index)
    require(anchor_weight > 0, "An unshifted positive term is required")
    return scale, anchor_weight, anchor, {e: c for e, c in remainder.items() if c}, pieces


def dependency_ids(references, records):
    out = set()

    def visit(i):
        if i in out:
            return
        out.add(i)
        if records[i][0] == "product":
            for j in records[i][1:]:
                visit(j)

    for i in references:
        visit(i)
    return sorted(out)


def pos_coeff(name, q):
    return [f"private theorem {name} : PositiveOnBudget axes {q} := fun _ x hx _ =>",
            f"  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx", ""]


def row_source(row, high, target, tables, actions, records, gs):
    size = len(high)
    upper = {5: "FiveSectionData", 6: "SixSectionData"}[size]
    j, q = next((j, q) for j, (a, q) in enumerate(tables[size]) if a == high)
    zero = (0,) * len(high)
    factor_data = [(polynomial(entries, size), m, ls) for entries, m, ls in target]
    refs = [i for f, _, ls in factor_data if min(f.values()) < 0 for i, _, _, _ in ls]
    ids = [-1, *dependency_ids(refs, records)]
    index = {i: k for k, i in enumerate(ids)}
    lines = [f"namespace Row{row}", "", f"private abbrev axes := {upper}.axes {j}", "",
             f"private def gen0 : List (Term {size}) := {term_list({zero:1})}", ""]
    lines += pos_coeff("sign0", "gen0")
    for i in ids[1:]:
        k = index[i]
        small, f = gs[i]
        high_poly = embed(f, small, high)
        lines += [f"private def gen{k} : List (Term {size}) := {term_list(high_poly)}", ""]
        kind, a, b = records[i]
        if min(f.values()) >= 0:
            lines += pos_coeff(f"sign{k}", f"gen{k}")
        elif kind == "star":
            star, others = high.index(a), [high.index(i) for i in b]
            lines += [f"private theorem sign{k} : PositiveOnBudget axes gen{k} := fun U =>",
                      f"  PrincipalSectionPositivity.evaluate_pos_of_check U axes {star} {others} 1 _",
                      "    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)", ""]
        elif kind == "factor":
            n, lower, r, positions, divisor, quo = face_data(high, small, f, tables, actions)
            module = {3: "TripleSectionData", 4: "FourSectionData", 5: "FiveSectionData"}[n]
            positive = {3: f"(fun U => ThreeAxisBudget.evaluate_pos U {lower})",
                        4: f"(fun U => NineMaximizers.evaluate_pos_table U {lower})",
                        5: f"(FiveSignCases.evaluate_pos {lower} (by decide +kernel))"}[n]
            lines += [f"private def embed{k} : Fin {n} → Fin {size} := {lean_vector(positions)}",
                      f"private def div{k} : List (Term {n}) := {term_list(divisor)}",
                      f"private def co{k} : List (Term {n}) := {term_list(quo)}", "",
                      f"private theorem sign{k} : PositiveOnBudget axes gen{k} := by",
                      f"  have h : PositiveOnBudget ({module}.axes {lower}) div{k} :=",
                      f"    SectionFactorBudget.positive_factor _ ({module}.terms {lower}) div{k} co{k}",
                      f"      {positive} (by decide +kernel) (by decide +kernel)",
                      f"  exact SectionEmbedding.positive_of_equal_table axes {degree(high_poly)} gen{k}",
                      f"    (SectionEmbedding.liftTable embed{k} div{k}) (by decide +kernel)",
                      f"    (SectionEmbedding.positive_lift {r} _ axes embed{k} (by decide +kernel)",
                      "      (by decide +kernel) _ h)", ""]
        elif kind == "product":
            aa, bb = index[a], index[b]
            lines += [f"private theorem sign{k} : PositiveOnBudget axes gen{k} :=",
                      f"  SectionEmbedding.positive_of_two_factors axes {degree(high_poly)} gen{k} gen{aa} gen{bb}",
                      f"    (by decide +kernel) sign{aa} sign{bb}", ""]
    lines += [f"private def gen : Fin {len(ids)} → List (Term {size}) := " + lean_vector(
        [f"gen{k}" for k in range(len(ids))]), "",
        f"private theorem sign (k : Fin {len(ids)}) : PositiveOnBudget axes (gen k) := by", "  fin_cases k"]
    lines += [f"  · exact sign{k}" for k in range(len(ids))]
    lines += [""]
    product = {zero: 1}
    factor_ids = []
    for k, (f, m, multipliers) in enumerate(factor_data):
        lines += [f"private def fac{k} : List (Term {size}) := {term_list(f)}", ""]
        factor_ids.extend([k] * m)
        for _ in range(m):
            product = multiply(product, f)
        if min(f.values()) >= 0:
            lines += pos_coeff(f"factorPos{k}", f"fac{k}")
            continue
        scale, b, anchor, remainder, ls = decompose(f, multipliers, high, gs)
        powers = list(f) + list(remainder)
        for _, e, i in ls:
            sup, p = gs[i]
            powers.extend(tuple(a+b for a,b in zip(e,v)) for v in embed(p,sup,high))
        d = max(max(e) for e in powers)
        raw = [f"  (⟨{c}, {lean_vector(e)}⟩, {index[i]})" for c,e,i in ls]
        lines += [f"private def rem{k} : List (Term {size}) := {term_list(remainder)}",
                  f"private def pieces{k} : List (Term {size} × Fin {len(ids)}) := [" + ",\n".join(raw) + "]", "",
                  f"private theorem factorPos{k} : PositiveOnBudget axes fac{k} :=",
                  f"  SectionCombination.positive_of_check axes {d} {scale} {b} fac{k} gen {index[anchor]}",
                  f"    rem{k} pieces{k} (by decide +kernel) (sign _) (fun p _ => sign p.2)", ""]
    require(q == product, "Signed normalized factorization")
    flist = "[" + ", ".join(f"fac{k}" for k in factor_ids) + "]"
    lines += [f"theorem evaluate_pos : PositiveOnBudget axes ({upper}.terms {j}) := by",
              f"  apply SectionFactorBudget.positive_product _ _ {flist} (by decide +kernel)",
              "  intro f hf", "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf"]
    if len(factor_ids) == 1:
        lines.append(f"  exact hf ▸ factorPos{factor_ids[0]}")
    else:
        lines.append("  rcases hf with " + " | ".join("rfl" for _ in factor_ids))
        lines.extend(f"  · exact factorPos{k}" for k in factor_ids)
    return j, lines + ["", f"end Row{row}", ""]


def render():
    source = json.loads((HERE / "HoldenSubface.json").read_text(encoding="utf8"))
    records = source["generators"]
    gs = generators(records)
    tables, actions = lower_tables(), physical_actions()
    cases = [(tuple(a), fs) for a, fs in source["cases"] if len(a) == 5]
    rows = [row_source(i, a, fs, tables, actions, records, gs) for i, (a, fs) in enumerate(cases)]
    require(len(rows) == 14 and len({j for j, _ in rows}) == 14, "Distinct five-axis certificates")
    result = {}
    for part, group in enumerate(GROUPS):
        name = f"FiveSubface{group}"
        lines = ["import MDO4.SectionCombination", "import MDO4.SectionEmbedding", "import MDO4.FiveSectionData",
                 "import MDO4.NineMaximizers", "", "/-! Positive factors from proper-face certificates. -/",
                 f"namespace OMA.MDO4.{name}", "", "open SectionPolynomial (Term)",
                 "open SectionFactorBudget (PositiveOnBudget)", "",
                 "set_option maxRecDepth 30000", "set_option maxHeartbeats 10000000", ""]
        for _, content in rows[part*4:(part+1)*4]:
            lines += content
        result[name] = "\n".join(lines + [f"end OMA.MDO4.{name}", ""])
    indices = [j for j, _ in rows]
    lines = [f"import MDO4.FiveSubface{g}" for g in GROUPS]
    lines += ["", "/-! Fourteen residual five-axis budgets with positive proper-face decompositions. -/",
              "namespace OMA.MDO4.FiveSubfaceBudget", "", "open SectionFactorBudget (PositiveOnBudget)",
              "", f"private def row : Fin 14 → Fin 73 := {lean_vector(indices)}", "",
              "def cases : Finset (Fin 73) := Finset.univ.image row", "",
              "theorem cases_card : cases.card = 14 := by decide +kernel", "",
              "theorem evaluate_pos (j : Fin 73) (hj : j ∈ cases) :",
              "    PositiveOnBudget (FiveSectionData.axes j) (FiveSectionData.terms j) := by",
              "  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj", "  fin_cases t"]
    lines += [f"  · exact FiveSubface{GROUPS[i//4]}.Row{i}.evaluate_pos" for i in range(14)]
    result["FiveSubfaceBudget"] = "\n".join(lines + ["", "end OMA.MDO4.FiveSubfaceBudget", ""])
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    for name, source in render().items():
        (args.destination / f"{name}.lean").write_text(source, encoding="utf8", newline="\n")
