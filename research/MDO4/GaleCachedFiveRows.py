"""Cache the seventy-three five-axis sections of an assembled MDO4 source."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path

from GaleStandaloneSections import once
from SectionTree import read_sections, render_data, shared_trees
from standalone.tables import inline


HERE = Path(__file__).resolve().parent


def cache_five(source):
    """Use the exact ordered tables and give each sign check its own decision."""
    nodes, roots = shared_trees({5: read_sections()[5]})
    data = render_data(nodes, roots).replace("SectionTreeData", "FiveSectionTrees")
    data = once(data, "#[l1,l2,l3,l4,l5,l6]", "#[l1,l2,l3,l4,l5]")
    decoder = ""
    if "namespace OMA.MDO4.SectionTree\n" not in source:
        decoder = inline((HERE / "SectionTree.lean").read_text(encoding="utf-8"))
    table = "namespace OMA.MDO4.FiveSectionData\n"
    source = once(source, table, decoder+inline(data)+table)
    terms = "def terms : Fin 73 → List (SectionPolynomial.Term 5) :=\n"
    source = once(source, terms+"  fun j => OMA.MDO4.GaleFastSectionDecode.table (axes j)",
                  terms+"  fun j => SectionTree.terms 5 FiveSectionTrees.levels (FiveSectionTrees.roots5 j)")
    classification = ("theorem mem_coefficientCases_iff : ∀ j : Fin 73,\n"
                      "    j ∈ coefficientCases ↔ positiveCoefficients (terms j) = true := by\n")
    return once(source, classification+"  decide +kernel\n",
                classification+"  intro j\n  fin_cases j <;> decide +kernel\n")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("sources", type=Path, nargs="+")
    args = parser.parse_args()
    args.output.mkdir(exist_ok=True, parents=True)
    destinations = [args.output/path.name for path in args.sources]
    resolved = {path.resolve() for path in destinations}
    if len(resolved) != len(destinations) or resolved.intersection(p.resolve() for p in args.sources):
        raise ValueError("Choose distinct input names and a separate candidate output directory")
    for path, dest in zip(args.sources, destinations):
        before = path.read_bytes()
        after = cache_five(before.decode("utf-8")).encode("utf-8")
        dest.write_bytes(after)
        print(path.name, len(before), len(after), sha256(after).hexdigest())


if __name__ == "__main__":
    main()
