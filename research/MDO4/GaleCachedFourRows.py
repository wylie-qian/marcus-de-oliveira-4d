"""Use the exact balanced base-256 values of the forty four-axis sections in a standalone source."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import re

from GaleStandaloneSections import once
from SectionTree import read_sections


def four_radices():
    radices = []
    for _, table in read_sections()[4]:
        encoded = 0
        for powers, coefficient in table:
            if not -128 <= coefficient < 128 or not all(0 <= e < 4 for e in powers):
                raise ValueError("A four-axis monomial exceeds the balanced radix")
            address = sum(e << (2*(3-i)) for i, e in enumerate(powers))
            encoded += coefficient << (8*address)
        decoded = []
        remaining = encoded
        for address in range(4**4):
            coefficient = (remaining+128)%256-128
            if coefficient:
                powers = tuple((address >> (2*(3-i)))%4 for i in range(4))
                decoded.append((powers, coefficient))
            remaining = (remaining-coefficient)//256
        if remaining or decoded != list(table):
            raise ValueError("The cached integer changes the section's ordered sparse polynomial")
        radices.append(encoded)
    return radices


def radix_source():
    values = ",\n  ".join(hex(n) for n in four_radices())
    return ("private def sectionRadices : Array ℤ := #[\n  " + values + "]\n\n"
            "def sectionRadix (j : Fin 40) : ℤ := sectionRadices[j.val]?.getD 0\n\n")


def cache_four(source):
    header = "def terms : Fin 40 → List (SectionPolynomial.Term 4) :=\n"
    source = once(source, header+"  fun j => OMA.MDO4.GaleFastSectionDecode.table (axes j)",
                  radix_source()+header+"  fun j => OMA.MDO4.GaleFastSectionDecode.fromRadix 4 (sectionRadix j)")
    old = "GaleSectionValue.signedValue (FourSectionData.axes (factorIndex t)) (GaleSectionValue.point 4)"
    if source.count(old) != 2:
        raise ValueError("Expected the two references to the four-axis factor comparison")
    return source.replace(old, "FourSectionData.sectionRadix (factorIndex t)")


def use_factored_rows(source):
    """Use the known polynomial formulas directly on their fourteen four-axis rows."""
    formulas = "namespace OMA.MDO4.FourAxisFactors\n"
    start = source.index("section Formulas\n", source.index(formulas))
    finish = source.index("end Formulas\n", start)+len("end Formulas\n")
    algebra = source[start:finish]
    source = source[:start]+source[finish:]
    data = "namespace OMA.MDO4.FourSectionData\n"
    prefix = (formulas+"\n"+algebra+"\n"
              "def sectionRadix (t : Fin 14) : ℤ :=\n  let x := GaleSectionValue.point 4\n"
              "  factoredPolynomial t (x 0) (x 1) (x 2) (x 3)\n\nend OMA.MDO4.FourAxisFactors\n\n")
    source = once(source, data, prefix+data)
    match = re.search(r"def factorIndex : Fin 14 → Fin 40 := !\[([0-9, ]+)\]", source)
    if not match:
        raise ValueError("The correspondence between factor formulas and four-axis rows is missing")
    ids = [int(n) for n in match[1].split(",")]
    if len(ids)!=14 or len(set(ids))!=14 or any(i not in range(40) for i in ids):
        raise ValueError("Unexpected factor index")
    lookup = ", ".join(f"some {ids.index(i)}" if i in ids else "none" for i in range(40))
    lookup_source = "def factorFor : Fin 40 → Option (Fin 14) := !["+lookup+"]"
    checked = Path(__file__).with_name("FourFactoredTable.lean").read_text(encoding="utf8")
    if lookup_source not in checked:
        raise ValueError("The formula selection differs from the kernel-checked lookup")
    header = "def terms : Fin 40 → List (SectionPolynomial.Term 4) :=\n"
    source = once(source, header+"  fun j => OMA.MDO4.GaleFastSectionDecode.table (axes j)",
                  lookup_source+"\n\n"+header+
                  "  fun j => match factorFor j with\n"
                  "    | some t => GaleFastSectionDecode.fromRadix 4 (FourAxisFactors.sectionRadix t)\n"
                  "    | none => GaleFastSectionDecode.table (axes j)")
    start = source.index("private def factorRadix (t : Fin 14)")
    finish = source.index("set_option maxRecDepth 24000 in\nset_option maxHeartbeats 16000000 in\n"
                          "theorem value_eq_factoredPolynomial", start)
    fast = ("private theorem factorFor_index : ∀ t, FourSectionData.factorFor (factorIndex t) = some t := by\n"
            "  decide +kernel\n\n"
            "private theorem factor_table_eq (t : Fin 14) :\n"
            "    FourSectionData.terms (factorIndex t) = GaleFastSectionDecode.fromRadix 4 "
            "(FourAxisFactors.sectionRadix t) := by\n"
            "  simp only [FourSectionData.terms, factorFor_index]\n\n")
    return source[:start]+fast+source[finish:]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("sources", type=Path, nargs="+")
    parser.add_argument("--factored",action="store_true",help="use the existing fourteen factor formulas")
    args = parser.parse_args()
    args.output.mkdir(exist_ok=True, parents=True)
    for path in args.sources:
        dest = args.output/path.name
        if dest.resolve() == path.resolve():
            raise ValueError("The candidate output directory must be separate")
        encode = use_factored_rows if args.factored else cache_four
        data = encode(path.read_text(encoding="utf8")).encode("utf8")
        dest.write_bytes(data)
        print(path.name, len(data), sha256(data).hexdigest())
