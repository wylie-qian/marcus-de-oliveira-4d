"""Generate the Lean arithmetic checks for the six-axis coefficient tree."""

from argparse import ArgumentParser
from pathlib import Path

from SectionTree import read_sections, render_data, shared_trees, source_section


PREFIX = "GaleStandaloneHorner"
NAMESPACE = f"OMA.MDO4.{PREFIX}"


def lean(imports, documentation, body):
    header = "\n".join(f"import MDO4.{module}" for module in imports)
    return f"{header}\n\n/-! {documentation} -/\nnamespace {NAMESPACE}\n\n{body}\n\nend {NAMESPACE}\n"


def batch_data():
    return lean(("GaleNumeratorSectionHornerSix", "SectionTreeData"),
                "The inputs of the exact arithmetic checks for all six-axis coefficient trees.", """\
open GaleNumeratorSection (hornerBounds hornerCheck)
open GaleNumeratorSection.Six (bits)
open GalePeelingCheck (weights)
open SectionTreeData (levels roots6)
open SixSectionData (axes)

def row (group : Fin 8) (i : Fin 13) : Fin 103 := Fin.ofNat 103 (13*group.val+i.val)

def bounds (j : Fin 103) : Bool := hornerBounds (axes j) levels (roots6 j) bits

def comparison (j : Fin 103) (r : Fin 2) : Bool := hornerCheck (axes j) levels (roots6 j) (weights r) bits

def BoundsChecked (b : Fin 8) : Prop := ∀ i : Fin 13, bounds (row b i) = true

def ComparisonsChecked (b : Fin 8) : Prop := ∀ (i : Fin 13) (r : Fin 2), comparison (row b i) r = true

theorem row_covers (j : Fin 103) : ∃ b i, row b i = j := by
  let b : Fin 8 := ⟨j.val/13, by have hj := j.isLt; omega⟩
  let i : Fin 13 := ⟨j.val%13, Nat.mod_lt _ (by decide)⟩
  refine ⟨b,i,Fin.ext ?_⟩
  change (13*(j.val/13)+j.val%13)%103 = j.val
  rw [Nat.div_add_mod, Nat.mod_eq_of_lt j.isLt]""")


def batch(index):
    return lean((f"{PREFIX}Data",), f"The exact tree arithmetic for group {index} of the six-axis sections.", f"""\
set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
theorem groupBounds{index} : BoundsChecked {index} := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
theorem groupComparisons{index} : ComparisonsChecked {index} := by
  intro i r
  fin_cases i <;> fin_cases r <;> decide +kernel""")


def all_batches():
    cases = "\n".join(f"  · exact groupBounds{i}" for i in range(8))
    compares = "\n".join(f"  · exact groupComparisons{i}" for i in range(8))
    return lean(tuple(f"{PREFIX}{i}" for i in range(8)),
                "The real section identity from all the integer checks on the common coefficient tree.", f"""\
open GaleHeightNumerator (numerator)
open GaleMatchingCoordinates (extend)
open GaleNumeratorSection (sectionGap)
open SectionTreeData (levels roots6)
open SixSectionData (axes terms)

private theorem group_bounds (b : Fin 8) : BoundsChecked b := by
  fin_cases b
{cases}

private theorem group_comparisons (b : Fin 8) : ComparisonsChecked b := by
  fin_cases b
{compares}

theorem bounds_checked (j : Fin 103) : bounds j = true := by
  obtain ⟨b,i,rfl⟩ := row_covers j
  exact group_bounds b i

theorem comparison_checked (j : Fin 103) (r : Fin 2) : comparison j r = true := by
  obtain ⟨b,i,rfl⟩ := row_covers j
  exact group_comparisons b i r

/-- In the packed source the table equality is definitional. -/
theorem identity (htable : ∀ j, SectionTree.terms 6 levels (roots6 j) = terms j)
    (j : Fin 103) (x : Fin 6 → ℝ) :
    numerator (sectionGap (axes j) x) =
      (-12:ℝ)*12^10*extend (sectionGap (axes j) x) 2*SectionPolynomial.value x (terms j) :=
  GaleNumeratorSection.Six.Horner.identity_of_checks levels (roots6 j) j (htable j)
    (bounds_checked j) (comparison_checked j) x""")


def original():
    starts = tuple(range(0, 103, 16))
    cases = "\n".join(f"  · exact SectionTreeCheck6From{j // 16 * 16}.row{j}" for j in range(103))
    return lean((f"{PREFIX}All",) + tuple(f"SectionTreeCheck6From{i}" for i in starts),
                "Check the compact arithmetic against the original ordered sparse tables.", f"""\
open GaleHeightNumerator (numerator)
open GaleMatchingCoordinates (extend)
open GaleNumeratorSection (sectionGap)
open SectionTreeData (levels roots6)
open SixSectionData (axes terms)

set_option maxHeartbeats 0 in
private theorem original_terms (j : Fin 103) : SectionTree.terms 6 levels (roots6 j) = terms j := by
  fin_cases j
{cases}

theorem original_identity (j : Fin 103) (x : Fin 6 → ℝ) :
    numerator (sectionGap (axes j) x) =
      (-12:ℝ)*12^10*extend (sectionGap (axes j) x) 2*SectionPolynomial.value x (terms j) :=
  identity original_terms j x

#print axioms original_identity""")


def packed():
    return lean((f"{PREFIX}All",), "The unconditional identity when the six-axis table is the packed tree.", """\
open GaleHeightNumerator (numerator)
open GaleMatchingCoordinates (extend)
open GaleNumeratorSection (sectionGap)
open SixSectionData (axes terms)

theorem packed_identity (j : Fin 103) (x : Fin 6 → ℝ) :
    numerator (sectionGap (axes j) x) =
      (-12:ℝ)*12^10*extend (sectionGap (axes j) x) 2*SectionPolynomial.value x (terms j) :=
  identity (fun _ => rfl) j x

#print axioms packed_identity""")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--packed-preview", action="store_true",
                        help="also emit the replacement table and endpoint for an isolated packed build")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    sources = {"SectionTreeData": render_data(*shared_trees(read_sections())),
               f"{PREFIX}Data": batch_data(), f"{PREFIX}All": all_batches(),
               f"{PREFIX}Original": original()}
    sources.update({f"{PREFIX}{i}": batch(i) for i in range(8)})
    if args.packed_preview:
        raw = Path(__file__).with_name("SixSectionData.lean").read_text(encoding="utf8")
        sources["SixSectionData"] = source_section(raw, 6, 103).replace(
            "import MDO4.SectionPolynomial\n", "import MDO4.SectionTreeData\n", 1)
        sources[f"{PREFIX}Packed"] = packed()
    for name, source in sources.items():
        (args.output / (name + ".lean")).write_text(source, encoding="utf8", newline="\n")
    print(f"Wrote {len(sources)} Lean modules, {sum(len(s.encode('utf8')) for s in sources.values())} bytes.")


if __name__ == "__main__":
    main()
