"""Rebuild the finite principal-chart sign checks without storing the image coefficients."""
from argparse import ArgumentParser
from math import prod
from pathlib import Path
import re

import SparseTermEncoding as sparse
from IsoclinicGlobal import require

HERE = Path(__file__).resolve().parent
GROUPS = ("SixHarmonicPrincipal", "SixPrincipal0Part", "SixPrincipal7Part", "SixCrossedSmall")


def simplex_vertices():
    source = (HERE / "PrincipalCharts.lean").read_text(encoding="utf8")
    vertices = []
    for k in range(4):
        literal = re.search(rf"private abbrev v3{k} .*?:=\s*(!\[.*?\]\])", source, re.S)[1]
        rows = re.findall(r"!\[((?:true|false)(?:,(?:true|false))*)\]", literal)
        matrix = [tuple(flag == "true" for flag in row.split(",")) for row in rows]
        require(len(matrix) == 3 and all(len(row) == 3 for row in matrix), f"Malformed simplex {k}")
        vertices.append(matrix)
    return vertices


def coordinates(chart, y, vertices):
    if chart < 4:
        numerators = [sum(y[i] for i in range(3) if vertices[chart][i][j]) for j in range(3)]
        return 1 + sum(y), numerators
    i = chart - 4
    factor = 1 + y[i]
    denominator = factor * (1 + sum(y[j] for j in range(3) if j != i))
    numerators = list(y)
    numerators[i] = factor * denominator
    return denominator, numerators


def value(terms, degree, coords, unsigned=False):
    denominator, numerators = coords
    return sum((abs(c) if unsigned else c) * denominator ** (degree - sum(e)) *
               prod(numerators[i] ** e[i] for i in range(3)) for c, e in terms)


def codes_for(source, idx, count):
    body = re.search(rf"private def images{idx} : .*? := !\[(.*?)\]\s*\n\n", source, re.S)[1]
    charts = [list(map(int, re.findall(r"\d+", row))) for row in re.findall(r"\[([^\[\]]*)\]", body)]
    require(len(charts) == count, f"Wrong number of chart images for polynomial {idx}")
    return charts


def verify(terms, degree, side, images, margin, vertices):
    require(all(sum(e) <= degree for _, e in terms), "The degree does not cover the input polynomial")
    mass = max(value(terms, degree, coordinates(c, [1] * 3, vertices), unsigned=True)
               for c in range(len(images))) + margin
    width = mass.bit_length()
    bits = width + 1
    slots = side ** 3
    mask = ((1 << (bits * slots)) - 1) // ((1 << bits) - 1) << width
    point = [1 << (bits * side ** i) for i in range(3)]
    for chart, codes in enumerate(images):
        evaluated = value(terms, degree, coordinates(chart, point, vertices))
        original = sum((v // slots) << (bits * (v % slots)) for v in codes)
        shifted = evaluated - margin + mask
        require(original == evaluated, f"Expanded value differs on chart {chart}")
        require(shifted >= 0 and (shifted & mask) == mask, f"Negative coefficient on chart {chart}")
    return width


def render(path, vertices, dictionary=None):
    source = path.read_text(encoding="utf8")
    imports = source.splitlines()[0]
    body = [imports, "import MDO4.CompactPrincipalSigns", "",
            "/-! Principal polynomial signs on the original projective charts. -/",
            f"namespace OMA.MDO4.{path.stem}", "",
            "open SectionPolynomial (Term value)", "open ProjectiveSection (Represents)"]
    calls = list(re.finditer(r"ProjectiveSection\.chart_(pos|nonneg) (three|small) "
                             r"(\d+) (\d+) (\d+) p(\d+) images(\d+)", source))
    charts = calls[0][2]
    owner, count = ("PrincipalCharts", 7) if charts == "three" else ("ThreePrincipalCrossed", 6)
    body += [f"open {owner} ({charts})", ""]
    if dictionary is not None:
        body.insert(2, "import MDO4.CompactPrincipalData")
    for call in calls:
        sign, chart_name, bound, degree, radix, idx, image_idx = call.groups()
        require(chart_name == charts and idx == image_idx and int(radix) == int(bound) + 1,
                f"Inconsistent image metadata in {path.name}")
        polynomial = re.search(rf"(def p{idx} : List \(Term 3\) := .*?)\n\n", source, re.S)[1]
        terms = [(int(c), tuple(map(int, e.split(",")))) for c, e in
                 re.findall(r"⟨(-?\d+), !\[([\d ,]+)\]⟩", polynomial)]
        require(terms and all(len(e) == 3 for _, e in terms), f"Malformed polynomial {idx}")
        margin = int(sign == "pos")
        width = verify(terms, int(degree), int(radix), codes_for(source, idx, count), margin, vertices)
        args = f"{degree} {width}"
        box = f"(fun _ => {bound})"
        relation = "<" if margin else "≤"
        if dictionary is not None:
            ordered = [(e, c) for c, e in terms]
            dims, data = sparse.encode(ordered, dictionary)
            require(sparse.decode(dims, data, dictionary) == ordered, f"Sparse round-trip failed for {idx}")
            bases = "![" + ",".join(map(str, dims)) + "]"
            packed = format(int.from_bytes(data, "little"), "#x")
            predicate = "PositiveOn" if margin else "NonnegativeOn"
            body += [f"def p{idx} := CompactPrincipalData.table {bases} {len(terms)} {packed}", "",
                     "set_option maxRecDepth 32000 in", "set_option maxHeartbeats 12000000 in",
                     f"theorem p{idx}_{sign} : CompactPrincipalSigns.{predicate} {charts} p{idx} :=",
                     f"  CompactPrincipalSigns.{sign} {charts} {args} {box} p{idx} (by decide +kernel)", ""]
            continue
        body += [polynomial, "", "set_option maxRecDepth 32000 in", "set_option maxHeartbeats 12000000 in",
                 f"private theorem checked{idx} (c : Fin {count}) :",
                 f"    CompactPrincipalSigns.check {args} {margin} {box} ({charts} c) p{idx} = true := by",
                 "  fin_cases c <;> decide +kernel", "",
                 f"theorem p{idx}_{sign} (x : Fin 3 → ℝ)",
                 f"    (h : ∃ c y, (∀ i, 0 ≤ y i) ∧ Represents ({charts} c) x y) : 0 {relation} value x p{idx} :=",
                 f"  CompactPrincipalSigns.{sign} {charts} {args} {box} p{idx} checked{idx} x h", ""]
    body += [f"end OMA.MDO4.{path.stem}", ""]
    return "\n".join(body), len(calls), len(calls) * count


def data_source(dictionary):
    literal = "#[" + ", ".join(f"({a},{b})" for a, b in dictionary) + "]"
    return "\n".join(["import MDO4.SparseTermEncoding", "",
        "/-! Common integer coefficients and exponent differences of the principal factors. -/",
        "namespace OMA.MDO4.CompactPrincipalData", "",
        "private def dictionary : Array (ℤ × ℤ) := " + literal, "",
        "def table (bases : Fin 3 → ℕ) (length packed : ℕ) : List (SectionPolynomial.Term 3) :=",
        "  SparseTermEncoding.decode dictionary bases length packed", "",
        "end OMA.MDO4.CompactPrincipalData", ""])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--module", help="emit one principal sign module")
    parser.add_argument("--packed", action="store_true", help="encode all input polynomials with one dictionary")
    args = parser.parse_args()
    args.output.mkdir(exist_ok=True, parents=True)
    vertices = simplex_vertices()
    count = checks = old_bytes = new_bytes = 0
    dictionary = None
    if args.packed:
        paths = [p for group in GROUPS for p in HERE.glob(group + "[0-9]*.lean")]
        dictionary = sparse.codebook(sparse.literal_tables(paths)[0])
        data = data_source(dictionary)
        (args.output / "CompactPrincipalData.lean").write_text(data, encoding="utf8", newline="\n")
        new_bytes += len(data.encode())
    for group in GROUPS:
        for path in sorted(HERE.glob(group + "[0-9]*.lean")):
            if args.module and path.stem != args.module:
                continue
            emitted, n, m = render(path, vertices, dictionary)
            (args.output / path.name).write_text(emitted, encoding="utf8", newline="\n")
            old_bytes += len(path.read_text(encoding="utf8").encode())
            new_bytes += len(emitted.encode())
            count += n
            checks += m
    require(count > 0, "No principal polynomials selected")
    print(f"{count} polynomials, {checks} charts, {old_bytes} original bytes, {new_bytes} emitted bytes.")
