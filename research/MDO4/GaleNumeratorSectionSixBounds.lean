import MDO4.GaleNumeratorSectionSix

/-! The same radix bounds the actual numerator and table on all 103 six-axis sections. -/
namespace OMA.MDO4.GaleNumeratorSection.Six

set_option maxRecDepth 36000
set_option maxHeartbeats 0

private def VerifiedBounds (b : Fin 8) : Prop :=
  ∀ i : Fin 13, boundsCheck (Fin.ofNat 103 (13*b.val+i.val)) = true

private theorem group0 : VerifiedBounds 0 := by intro i; fin_cases i <;> decide +kernel
private theorem group1 : VerifiedBounds 1 := by intro i; fin_cases i <;> decide +kernel
private theorem group2 : VerifiedBounds 2 := by intro i; fin_cases i <;> decide +kernel
private theorem group3 : VerifiedBounds 3 := by intro i; fin_cases i <;> decide +kernel
private theorem group4 : VerifiedBounds 4 := by intro i; fin_cases i <;> decide +kernel
private theorem group5 : VerifiedBounds 5 := by intro i; fin_cases i <;> decide +kernel
private theorem group6 : VerifiedBounds 6 := by intro i; fin_cases i <;> decide +kernel
private theorem group7 : VerifiedBounds 7 := by intro i; fin_cases i <;> decide +kernel

private theorem group_checked (b : Fin 8) : VerifiedBounds b := by
  fin_cases b
  · exact group0
  · exact group1
  · exact group2
  · exact group3
  · exact group4
  · exact group5
  · exact group6
  · exact group7

/-- Every table homogenizes to degree nine and fits the common 69-bit radix. -/
theorem allBounds (j : Fin 103) : boundsCheck j = true := by
  let b : Fin 8 := ⟨j.val/13, by have hj := j.isLt; omega⟩
  let i : Fin 13 := ⟨j.val%13, Nat.mod_lt _ (by decide)⟩
  have he : Fin.ofNat 103 (13*b.val+i.val) = j := by
    apply Fin.ext
    change (13*(j.val/13)+j.val%13)%103 = j.val
    rw [Nat.div_add_mod, Nat.mod_eq_of_lt j.isLt]
  simpa only [he] using group_checked b i

end OMA.MDO4.GaleNumeratorSection.Six
