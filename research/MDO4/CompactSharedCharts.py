"""Write the 27 exact sign certificates for section 5 using one common positive-factor table."""
from argparse import ArgumentParser
import json
from pathlib import Path
import tempfile

import SharedSingletonData as original
from IsoclinicGlobal import require


def vector(items):
    return "![" + ",".join(map(str, items)) + "]"


def integer_table(rows):
    values = [v for row in rows for v in row]
    require(values and all(isinstance(v, int) and v >= 0 for v in values), "Invalid exponent table")
    width = max(1, max(values).bit_length())
    packed = sum(v << (i*width) for i, v in enumerate(values))
    mask = (1 << width)-1
    require(all((packed >> (i*width)) & mask == v for i, v in enumerate(values)), "Exponent table mismatch")
    return f"digits {width} {packed:#x}"


def factor_code(p):
    rows = sorted(p.items())
    word = lambda e, c: c*256 + sum(x << (2*j) for j, x in enumerate(e))
    require(all(len(e) == 4 and all(0 <= x < 4 for x in e) and c > 0 for e, c in rows),
            "A factor coefficient or exponent does not fit")
    bits = max(word(e, c).bit_length() for e, c in rows)
    packed = sum(word(e, c) << (i*bits) for i, (e, c) in enumerate(rows))
    for i, (e, c) in enumerate(rows):
        w = packed >> (i*bits) & ((1 << bits)-1)
        require((tuple(w >> (2*j) & 3 for j in range(4)), w >> 8) == (e, c), "Factor decoding mismatch")
    return f"factor {len(rows)} {bits} {packed:#x}"


def write_module(folder, name, lines):
    path = folder/(name + ".lean")
    path.write_text("\n".join(lines) + "\n", encoding="utf8", newline="\n")
    return path.stat().st_size


def render(folder):
    folder.mkdir(parents=True, exist_ok=True)
    raw = json.loads((original.HERE/"shared-singleton-maps.json").read_text())
    facts = json.loads((original.HERE/"shared-singleton-factors.json").read_text())
    maps = [{original.exponents(e, 10): c for e, c in p} for p in raw["polynomials"]]
    pool = [{tuple(e): c for e, c in p} for p in facts["factors"]]
    pool_name = "CompactSharedFactors"
    total = write_module(folder, pool_name, [
        "import MDO4.CompactSharedCharts", "", "namespace OMA.MDO4." + pool_name,
        "open CompactSharedCharts", "open SectionPolynomial (Term)", "",
        *(f"def f{i} : List (Term 4) := {factor_code(p)}" for i, p in enumerate(pool)),
        "", "end OMA.MDO4." + pool_name,
    ])
    q = original.section_terms(5, original.AXES)
    require(len(raw["charts"]) == len(facts["charts"]) == 27, "Incomplete chart list")
    for index, ((order, shape, branch, source), (indices, powers)) in enumerate(zip(raw["charts"], facts["charts"])):
        tag = f".{original.ORDERS[tuple(order)]} .{original.SHAPES[shape]} .{original.BRANCHES[branch]}"
        factors = [pool[i] for i in indices]
        coords = []
        for i, ((num, den), bounds) in enumerate(zip(powers, original.formula_bounds(order, shape, branch))):
            n, d = (original.expand(factors, v) for v in (num, den))
            require((n, d) == original.scalar_pair(maps, source[i], i, branch), "Reduced coordinate differs")
            coords.append(bounds.n * original.from_terms(d) + bounds.d * original.from_terms(n))
        sections = [original.coefficients(q, branch, i, j) for i, j in original.PAIRS]
        bounds = [original.sign_bounds(s, factors, powers) for s in sections]
        shape_field = "fun _ => 0"
        if branch == "mid":
            shape_field = vector(f"{original.shape_code(s, powers, v[0]):#x}" for s, v in zip(sections, bounds))
        module = f"CompactShared{index:02d}"
        branch_name = "." + original.BRANCHES[branch]
        lines = ["import MDO4." + pool_name, "", "namespace OMA.MDO4." + module,
                 "open CompactSharedCharts CompactSharedFactors", "", "set_option maxRecDepth 96000",
                 "set_option maxHeartbeats 0", "", f"private def a : Data {len(factors)} where",
                 "  row := " + vector(f"f{j}" for j in indices),
                 "  numerator := " + integer_table([d[0] for d in powers]),
                 "  denominator := " + integer_table([d[1] for d in powers]),
                 "  coordinateBox := " + integer_table([v.degree for v in coords]),
                 "  coordinateWidth := " + vector(v.mass.bit_length() for v in coords),
                 "  clearing := " + integer_table([v[0] for v in bounds]),
                 "  box := " + integer_table([v[1] for v in bounds]),
                 "  width := " + vector(v[2] for v in bounds), "  shape := " + shape_field, "",
                 f"private def test (k : Fin 8) := signTest a {branch_name} k", ""]
        check = "horner_checked" if branch == "mid" else "plain_checked"
        # Give each sign its own kernel check so the preceding normalization state can be released.
        for k in range(8):
            lines += [f"private theorem h{k} : test {k} = true := by",
                      f"  apply {check} a {branch_name} {k} <;> decide +kernel", ""]
        lines += [f"theorem signs : SharedSingletonChart.Signs {tag} := by",
                  "  apply CompactSharedCharts.signs a", "  · decide +kernel",
                  "  · intro i", "    fin_cases i <;> decide +kernel", "  · intro k", "    fin_cases k",
                  *(f"    · exact h{i}" for i in range(8)), "", "end OMA.MDO4." + module]
        total += write_module(folder, module, lines)
    return total


def single_file(target):
    with tempfile.TemporaryDirectory(prefix="mdo4-shared-charts-") as temp:
        folder = Path(temp)
        render(folder)
        chunks = ["import MDO4.CompactSharedCharts", "",
                  "/-! All 27 rational charts and eight exact signs per chart for section 5. -/", ""]
        for name in ["CompactSharedFactors", *(f"CompactShared{i:02d}" for i in range(27))]:
            lines = (folder/(name+".lean")).read_text(encoding="utf8").splitlines()
            chunks += [l for l in lines if not l.startswith("import ")]
    target.write_text("\n".join(chunks) + "\n", encoding="utf8", newline="\n")
    return target.stat().st_size


def section_source():
    source = (original.HERE/"SixSharedSingleton.lean").read_text(encoding="utf8")
    return source.replace("SharedSingletonSign", "CompactShared").replace("SixSharedSingleton", "CompactSharedSection")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--single-file", action="store_true", help="combine the 27 charts in one Lean file")
    parser.add_argument("--section", action="store_true", help="also write the strict sign and budget of row 5")
    args = parser.parse_args()
    if args.section and args.single_file:
        parser.error("The section imports the separate chart modules")
    size = single_file(args.output) if args.single_file else render(args.output)
    if args.section:
        (args.output/"CompactSharedSection.lean").write_text(section_source(), encoding="utf8", newline="\n")
    print(f"27 charts, 162 coordinate identities and 216 signs in {size:,} source bytes.")
