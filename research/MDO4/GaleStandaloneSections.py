"""Replace the shared section tree in assembled MDO4 candidates by exact arithmetic."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path

from SectionTree import FAMILIES
from standalone.source import commands
from standalone.tables import inline
from verify import HERE


FACTOR_CACHE = """private def factorRadix (t : Fin 14) : ℤ :=
  let x := GaleSectionValue.point 4
  FourAxisFactors.factoredPolynomial t (x 0) (x 1) (x 2) (x 3)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 50000000 in
private theorem factor_radix_eq (t : Fin 14) :
    GaleSectionValue.signedValue (FourSectionData.axes (factorIndex t)) (GaleSectionValue.point 4) =
      factorRadix t := by
  fin_cases t <;> decide +kernel

private theorem factor_table_eq (t : Fin 14) :
    FourSectionData.terms (factorIndex t) = GaleFastSectionDecode.fromRadix 4 (factorRadix t) := by
  change GaleFastSectionDecode.fromRadix 4
    (GaleSectionValue.signedValue (FourSectionData.axes (factorIndex t)) (GaleSectionValue.point 4)) = _
  rw [factor_radix_eq]

"""


def once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"Expected exactly one occurrence of {old!r}")
    return source.replace(old, new, 1)


def evaluator_source():
    evaluator = inline((HERE / "GaleSectionValue.lean").read_text(encoding="utf-8"))
    core, separator, _ = evaluator.partition("abbrev Row := Matching")
    if not separator:
        raise ValueError("The evaluator's finite-data views are missing")
    decoder = inline((HERE / "GaleFastSectionDecode.lean").read_text(encoding="utf-8"))
    return core.rstrip() + "\n\nend OMA.MDO4.GaleSectionValue\n\n" + decoder


def remove_verified_subset(source, evaluator, namespace):
    scope = f"namespace OMA.MDO4.{namespace}\n"
    close = f"end OMA.MDO4.{namespace}\n"
    if scope not in source:
        return source
    if source.count(scope) != 1:
        raise ValueError(f"Expected one source fragment for {namespace}")
    start = source.index(scope)
    if start < source.index("end OMA.MDO4.SectionTreeData\n"):
        raise ValueError(f"The shared declarations in {namespace} precede the replacement table")
    stop = source.index(close, start) + len(close)
    ref_start = evaluator.index(scope)
    ref_stop = evaluator.index(close, ref_start) + len(close)
    reference = iter(block.split() for _, _, block in commands(evaluator[ref_start:ref_stop]))
    for _, _, block in commands(source[start:stop]):
        tokens = block.split()
        if not any(candidate == tokens for candidate in reference):
            raise ValueError(f"The shared declarations in {namespace} differ")
    return source[:start] + source[stop:]


def replace_section_tree(source):
    """Keep every axis table and compute its ordered coefficients with the Gale evaluator."""
    start = "namespace OMA.MDO4.SectionTree\n"
    end = "end OMA.MDO4.SectionTreeData\n"
    if source.count(start) != 1 or source.count(end) != 1:
        raise ValueError("Expected one inlined section tree with its coefficient data")
    evaluator = evaluator_source()
    scope = "namespace OMA.MDO4.GaleSectionValue\n"
    if scope in source:
        # The signed numerator uses the same matching rows through their public views.
        # Move the common declarations to the evaluator and keep the later views in scope.
        at = source.index(scope)
        if source.count(scope) != 1 or at < source.index(end):
            raise ValueError("Unexpected placement of the signed matching rows")
        close = "end OMA.MDO4.GaleSectionValue\n"
        stop = source.index(close, at) + len(close)
        views = source.find("abbrev Row := Matching", at, stop)
        if views >= 0:
            shared = " ".join(source[at:views].split())
            if not " ".join(evaluator.split()).startswith(shared):
                raise ValueError("The signed numerator and the evaluator use different matching rows")
            source = source[:at] + scope + "\n" + source[views:]
        else:
            source = remove_verified_subset(source, evaluator, "GaleSectionValue")
    source = remove_verified_subset(source, evaluator, "GaleFastSectionDecode")
    lo = source.index(start)
    hi = source.index(end, lo) + len(end)
    source = source[:lo] + evaluator + source[hi:]
    for s, _, count in FAMILIES:
        header = f"def terms : Fin {count} → List (SectionPolynomial.Term {s}) :="
        old = f"{header} fun j => SectionTree.terms {s} SectionTreeData.levels (SectionTreeData.roots{s} j)"
        new = f"{header}\n  fun j => OMA.MDO4.GaleFastSectionDecode.table (axes j)"
        source = once(source, old, new)
    if "SectionTree" in source:
        raise ValueError("An additional declaration still uses the removed section tree")
    factor = ("set_option maxRecDepth 24000 in\nset_option maxHeartbeats 16000000 in\n"
              "theorem value_eq_factoredPolynomial {R : Type*}")
    source = once(source, factor, FACTOR_CACHE + factor)
    proof = source.index("\n  fin_cases t", source.index(factor))
    return source[:proof] + "\n  rw [factor_table_eq t]" + source[proof:]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("candidates", type=Path, nargs="+")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    for inp in args.candidates:
        out = args.output / inp.name
        if inp.resolve() == out.resolve():
            raise ValueError(f"Choose a separate output directory for {inp.name}")
        old = inp.read_bytes()
        new = replace_section_tree(old.decode("utf-8")).encode("utf-8")
        out.write_bytes(new)
        print(f"{out.name}: {len(old):,} to {len(new):,} bytes, "
              f"saved {len(old)-len(new):,}; SHA-256 {sha256(new).hexdigest()}")


if __name__ == "__main__":
    main()
