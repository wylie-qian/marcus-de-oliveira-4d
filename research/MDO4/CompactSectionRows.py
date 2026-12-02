"""Generate the two-base Lean certificates for the nonrectangle six-axis rows."""

from argparse import ArgumentParser
from math import prod
from pathlib import Path
import re

from Certificate import check
from CompactSectionFullValues import HERE, LAST, axes_in_order, basis_module, samples_module, vec


def rectangle_rows():
    source = (HERE / "ContactRectangleRows.lean").read_text(encoding="utf-8")
    match = re.search(r"^def cases\s*:[^\n]*:=\s*\{([^}]+)\}", source, re.M)
    check(match is not None, "The selected rectangle rows are missing")
    rows = tuple(map(int, match[1].split(",")))
    check(len(rows) == len(set(rows)) == 15 and all(0 <= j < 103 for j in rows),
          "The canonical rectangle row list has changed")
    return frozenset(rows)


def selection_module(excluded, reuse_verified_values):
    if reuse_verified_values:
        value_import = "CompactSectionAllSamplesFull"
        value_namespace = "CompactSectionAllSamples"
        basis_namespace = "CompactSectionAllBasis"
    else:
        value_import = "MDO4.CompactSectionRowsValues"
        value_namespace = "CompactSectionRowsValues"
        basis_namespace = "CompactSectionRowsBasis"

    head = f"""import {value_import}
import MDO4.CompactSectionRecovery
import MDO4.ContactRectangleRows

/-! Exact squares for the 88 six-axis sections without a contact rectangle. -/
namespace OMA.MDO4.CompactSectionRows

open CompactSectionRecovery (box point FactorFits Sample square_of_samples)
open CompactSectionMixedBases (place)
open {value_namespace}
open SixSectionData (axes terms)
open MvPolynomial SpectralCoefficientBound SpectralEliminant SectionPolynomial

/-- The rows certified numerically are precisely the complement of the rectangle rows. -/
def checkedRows : Finset (Fin 103) := Finset.univ \\ ContactRectangleRows.cases

theorem checkedRows_card : checkedRows.card = 88 := by decide +kernel

private theorem sample_of_checked (j : Fin 103) (b : Fin 7) (a : Fin 6 → Fin 13)
    (p : Fin 6 → ℕ) (w : ℕ)
    (ha : a = axes j) (hp : p = place (box j))
    (hl : a (Fin.last 5) = {basis_namespace}.axis b)
    (h : Checked b a p w (terms j)) : Sample j ((2:ℤ)^w) := by
  have hh := eliminant_of_checked b a p w (terms j) hl h
  change eliminant (TripleKroneckerValue.gap a (fun i => (2:ℤ)^(w*p i))) =
      -(432:ℤ)*(value (fun i => (2:ℤ)^(w*p i)) (terms j))^2 at hh
  have hpoint : (fun i => (2:ℤ)^(w*p i)) = point j ((2:ℤ)^w) := by
    funext i
    simp only [point,hp,pow_mul]
  rw [ha,hpoint] at hh
  unfold Sample
  rw [CompactSectionRecovery.eval_section_gap]
  exact hh

private theorem square_of_pair (j : Fin 103) (b : Fin 7) (a : Fin 6 → Fin 13)
    (p : Fin 6 → ℕ) (hs : a = axes j ∧ p = place (box j) ∧
      a (Fin.last 5) = {basis_namespace}.axis b)
    (hf : FactorFits j) (h38 : Checked b a p 38 (terms j)) (h40 : Checked b a p 40 (terms j)) :
    eliminant (sectionGap (axes j)) =
      -(432 : MvPolynomial (Fin 6) ℤ)*(polynomial (terms j))^2 :=
  square_of_samples j hf (sample_of_checked j b a p 38 hs.1 hs.2.1 hs.2.2 h38)
    (sample_of_checked j b a p 40 hs.1 hs.2.1 hs.2.2 h40)

set_option maxRecDepth 96000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
/-- Every selected row has the eliminant square of its stated integral factor. -/
theorem square_of_mem (j : Fin 103) (hj : j ∈ checkedRows) :
    eliminant (sectionGap (axes j)) =
      -(432 : MvPolynomial (Fin 6) ℤ)*(polynomial (terms j))^2 := by
  fin_cases j
"""
    rows = []
    for j, aa in enumerate(axes_in_order()):
        if j in excluded:
            rows.append(f"  · exact False.elim ((by decide +kernel : ({j} : Fin 103) ∉ checkedRows) hj)")
        else:
            d = [7 if 3 <= a <= 6 else 5 for a in aa]
            p = vec(prod(d[:i]) for i in range(6))
            rows.extend([
                f"  · exact square_of_pair {j} {LAST.index(aa[-1])} {vec(aa)} {p}",
                f"      (by decide +kernel) (by decide +kernel) row{j}_38 row{j}_40",
            ])
    return head + "\n".join(rows) + """

/-- A nonrectangle row is among the sections with a checked square. -/
theorem square_of_not_rectangle (j : Fin 103) (hj : j ∉ ContactRectangleRows.cases) :
    eliminant (sectionGap (axes j)) =
      -(432 : MvPolynomial (Fin 6) ℤ)*(polynomial (terms j))^2 :=
  square_of_mem j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,hj⟩)

end OMA.MDO4.CompactSectionRows
"""


def generate(destination, reuse_verified_values):
    excluded = rectangle_rows()
    modules = destination / "MDO4"
    modules.mkdir(parents=True, exist_ok=True)
    if not reuse_verified_values:
        (modules / "CompactSectionRowsBasis.lean").write_text(
            basis_module().replace("CompactSectionAllBasis", "CompactSectionRowsBasis"), encoding="utf-8")
        (modules / "CompactSectionRowsValues.lean").write_text(
            samples_module(0, 103, [38, 40], "MDO4.CompactSectionRowsBasis", excluded)
            .replace("CompactSectionAllBasis", "CompactSectionRowsBasis")
            .replace("CompactSectionAllSamples", "CompactSectionRowsValues"), encoding="utf-8")
    (modules / "CompactSectionRows.lean").write_text(
        selection_module(excluded, reuse_verified_values), encoding="utf-8")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--reuse-verified-values", action="store_true",
                        help="benchmark only the dispatch with the earlier compiled sample module")
    args = parser.parse_args()
    generate(args.destination, args.reuse_verified_values)
