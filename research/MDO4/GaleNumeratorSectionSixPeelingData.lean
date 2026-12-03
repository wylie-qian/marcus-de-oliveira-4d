import MDO4.GaleNumeratorSectionSix

/-! The exact integer comparisons of the degree-ten numerators with the six-axis tables. -/
namespace OMA.MDO4.GaleNumeratorSection.Six.Peeling

open scoped Matrix
open SixSectionData (axes terms)

def weights : Fin 2 → Fin 7 → ℕ :=
  ![![1181,1476,331,1026,167,636,0], ![678,1142,788,1186,773,1354,0]]

def comparisonCheck (j : Fin 103) (r : Fin 2) : Bool :=
  fastCheck (axes j) (terms j) (weights r) bits

/-- Consecutive rows of the table, with the spare entry in the last group wrapping to row zero. -/
def RowsChecked (b : Fin 8) : Prop :=
  ∀ (i : Fin 13) (r : Fin 2), comparisonCheck (Fin.ofNat 103 (13*b.val+i.val)) r = true

theorem allRows_of_groups (h : ∀ b, RowsChecked b) (j : Fin 103) (r : Fin 2) :
    comparisonCheck j r = true := by
  let b : Fin 8 := ⟨j.val/13, by have hj := j.isLt; omega⟩
  let i : Fin 13 := ⟨j.val%13, Nat.mod_lt _ (by decide)⟩
  have he : Fin.ofNat 103 (13*b.val+i.val) = j := by
    apply Fin.ext
    change (13*(j.val/13)+j.val%13)%103 = j.val
    rw [Nat.div_add_mod, Nat.mod_eq_of_lt j.isLt]
  simpa only [he] using h b i r

end OMA.MDO4.GaleNumeratorSection.Six.Peeling
