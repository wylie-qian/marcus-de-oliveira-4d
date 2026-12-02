"""Write or check the shared coefficient subtrees of the four-, five- and six-axis sections."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from pathlib import Path
import re

from CompactSupportCover import lean_vectors
from IsoclinicGlobal import require
from SparseTermEncoding import terms_of


HERE = Path(__file__).resolve().parent
FAMILIES = ((4, "Four", 40), (5, "Five", 73), (6, "Six", 103))


def read_sections():
    rows = {}
    for degree, name, expected in FAMILIES:
        file = name + "SectionData.lean"
        source = (HERE / file).read_text(encoding="utf8")
        axes = lean_vectors(file, "private def axisOrder", "private theorem", degree)
        literals = re.findall(r"private def row\d+ : [^\n]*? := (\[.*?\])\s*\n\n", source, re.S)
        require(len(literals) == len(axes) == expected, f"Incomplete {name} section family")
        rows[degree] = [(a, terms_of(table)) for a, table in zip(axes, literals)]
    return rows


def shared_trees(rows):
    nodes = [[] for _ in range(7)]
    seen = [{} for _ in nodes]

    def insert(depth, terms):
        if not terms:
            return 0
        if depth == 0:
            require(len(terms) == 1 and terms[0][0] == (), "Repeated monomial in a section")
            c = terms[0][1]
            require(c != 0, "Unexpected zero coefficient")
            return 2*c if c > 0 else 1-2*c
        parts = [[] for _ in range(4)]
        for exponents, coefficient in terms:
            digit = exponents[0]
            require(0 <= digit < 4, "Individual degree exceeds three")
            parts[digit].append((exponents[1:], coefficient))
        children = tuple(insert(depth-1, part) for part in parts)
        if children not in seen[depth]:
            nodes[depth].append(children)
            seen[depth][children] = len(nodes[depth])
        return seen[depth][children]

    roots = {s: [insert(s, p) for _, p in sections] for s, sections in rows.items()}

    def restore(depth, node):
        if not node:
            return []
        if depth == 0:
            return [((), node//2 if node % 2 == 0 else -(node//2))]
        return [((digit, *e), c) for digit, child in enumerate(nodes[depth][node-1])
                for e, c in restore(depth-1, child)]

    for s, sections in rows.items():
        for node, (_, literal) in zip(roots[s], sections):
            require(restore(s, node) == list(literal), "Tree changes the ordered list of terms")
    return nodes, roots


def render_data(nodes, roots):
    lines = ["import MDO4.SectionTree", "", "namespace OMA.MDO4.SectionTreeData", "",
             "open SectionTree (Level)", ""]
    for depth, groups in enumerate(nodes):
        if not groups:
            continue
        ids = [node for children in groups for node in children]
        width = max(ids).bit_length()
        chunks = [sum(v << (i*width) for i, v in enumerate(ids[k:k+32])) for k in range(0, len(ids), 32)]
        require(all((chunks[k//32] >> (width*(k%32))) % (1 << width) == v for k, v in enumerate(ids)),
                "A packed child index changed")
        lines.extend([f"private def l{depth} : Level := ⟨{width}, #[",
                      ",\n".join("  " + ", ".join(hex(c) for c in chunks[k:k+4])
                                for k in range(0, len(chunks), 4)) + "]⟩", ""])
    lines.extend(["def levels : Array Level := #[l1,l2,l3,l4,l5,l6]", ""])
    for s, ids in roots.items():
        lines += [f"def roots{s} : Fin {len(ids)} → ℕ := ![" + ", ".join(map(str, ids)) + "]", ""]
    return "\n".join(lines + ["end OMA.MDO4.SectionTreeData", ""])


def source_section(body, s, count):
    """Use the common definition in an assembled section-data module."""
    body, n = re.subn(r"private def row\d+ : [^\n]*? := \[.*?\]\s*\n\n", "", body, flags=re.S)
    require(n == count, f"Expected {count} literal rows before changing the section source, found {n}")
    body, n = re.subn(r"(def terms : [^\n]*? :=) !\[\s*row0,.*?\]", lambda m: m[1] +
                       f" fun j => SectionTree.terms {s} SectionTreeData.levels (SectionTreeData.roots{s} j)",
                       body, flags=re.S)
    require(n == 1, "Expected one public section-data table")
    return body


def check_symmetries(rows):
    actions = lean_vectors("ContactOrbitData.lean", "def axisTable", "set_option", 13)
    require(len(actions) == 24, "Expected all physical relabelings")

    @lru_cache(maxsize=None)
    def canonical(pairs):
        return min(sum(e << (2*act[i]) for i, e in pairs) for act in actions)

    coeffs = {}
    for sections in rows.values():
        for axes, table in sections:
            for powers, c in table:
                key = canonical(tuple(sorted((a,e) for a,e in zip(axes,powers) if e)))
                require(coeffs.setdefault(key, c) == c, "Conflicting coefficients in a physical orbit")
    for s, sections in rows.items():
        exponents = tuple(e for e in product(range(4), repeat=s) if sum(e) <= 9)
        for axes, table in sections:
            original = dict(table)
            for e in exponents:
                key = canonical(tuple(sorted((a,v) for a,v in zip(axes,e) if v)))
                require(original.get(e, 0) == coeffs.get(key, 0), "Missing coefficient in an orbit")
    return len(coeffs)


def audit_sources(output, batch_size):
    equality = (HERE / "SectionRootDigitsCheck.lean").read_text(encoding="utf8")
    start = equality.index("private def equalTerms")
    end = equality.index("set_option", start)
    for s, name, count in FAMILIES:
        for start_row in range(0, count, batch_size):
            module = f"SectionTreeCheck{s}From{start_row}"
            lines = ["import MDO4.SectionTreeData", f"import MDO4.{name}SectionData", "",
                     f"namespace OMA.MDO4.{module}", "", "open SectionPolynomial (Term)", "", equality[start:end]]
            for j in range(start_row, min(count, start_row + batch_size)):
                lines.extend(["set_option maxRecDepth 96000 in", "set_option maxHeartbeats 64000000 in",
                              f"theorem row{j} : SectionTree.terms {s} SectionTreeData.levels "
                              f"(SectionTreeData.roots{s} {j}) = {name}SectionData.terms {j} :=",
                              "  equal_of_check _ _ (by decide +kernel)", ""])
            (output / (module + ".lean")).write_text("\n".join(lines + [f"end OMA.MDO4.{module}", ""]),
                                                    encoding="utf8", newline="\n")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--audit", action="store_true", help="emit exhaustive kernel comparisons in batches")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    rows = read_sections()
    nodes, roots = shared_trees(rows)
    data = render_data(nodes, roots)
    (args.output / "SectionTreeData.lean").write_text(data, encoding="utf8", newline="\n")
    print(f"216 ordered polynomial tables, {sum(len(t) for family in rows.values() for _, t in family):,} terms, "
          f"{check_symmetries(rows):,} nonzero coefficient orbits, {len(data.encode()):,} data-source bytes.")
    if args.audit:
        audit_sources(args.output, 16)
