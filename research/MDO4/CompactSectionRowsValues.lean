import MDO4.CompactSectionRowsBasis
import MDO4.SixSectionData

/-! Timed actual six-dimensional matching determinant checks. -/

namespace OMA.MDO4.CompactSectionRowsValues

open scoped BigOperators
open SectionPolynomial (Term)

private def point (place : Fin 6 → ℕ) (w : ℕ) (i : Fin 6) : ℤ := 2^(w*place i)
private def term (place : Fin 6 → ℕ) (w : ℕ) (t : Term 6) : ℤ :=
  t.coefficient * 2^(w*∑ i, place i*t.powers i)

private def total (place : Fin 6 → ℕ) (w : ℕ) : List (Term 6) → ℤ → ℤ
  | [], a => a
  | t::rest, a =>
    match a+term place w t with
    | .ofNat n => total place w rest (.ofNat n)
    | .negSucc n => total place w rest (.negSucc n)

private theorem term_eq (place : Fin 6 → ℕ) (w : ℕ) (t : Term 6) :
    term place w t = t.coefficient * ∏ i, point place w i ^ t.powers i := by
  simp only [term,point,← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum,Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun i _ => (Nat.mul_assoc _ _ _).symm

private theorem total_eq (place : Fin 6 → ℕ) (w : ℕ) (l : List (Term 6)) (a : ℤ) :
    total place w l a = a + SectionPolynomial.value (point place w) l := by
  induction l generalizing a with
  | nil => simp [total,SectionPolynomial.value]
  | cons t l ih =>
    rw [total,term_eq]
    generalize hu : a+t.coefficient*(∏ i, point place w i ^ t.powers i) = u
    cases u <;> simp only [] <;> rw [ih,← hu] <;>
      simp only [SectionPolynomial.value,Int.cast_id,add_assoc]

def Checked (basis : Fin 7) (axes : Fin 6 → Fin 13) (place : Fin 6 → ℕ)
    (w : ℕ) (terms : List (Term 6)) : Prop :=
  let v := point place w
  let k := (CompactSectionHeight.invariants axes v).1
  let q := total place w terms 0
  k ≠ 0 ∧ CompactSectionHeight.evaluate (CompactSectionRowsBasis.basis basis) axes v =
    -(3:ℤ)^4*k^2*(4*q)^2

instance (basis : Fin 7) (axes : Fin 6 → Fin 13) (place : Fin 6 → ℕ) (w : ℕ)
    (terms : List (Term 6)) : Decidable (Checked basis axes place w terms) := by
  unfold Checked
  infer_instance

theorem eliminant_of_checked (basis : Fin 7) (axes : Fin 6 → Fin 13) (place : Fin 6 → ℕ)
    (w : ℕ) (terms : List (Term 6)) (ha : axes (Fin.last 5) = CompactSectionRowsBasis.axis basis)
    (h : Checked basis axes place w terms) :
    let v := point place w
    SpectralEliminant.eliminant (TripleKroneckerValue.gap axes v) =
      -(432 : ℤ)*(SectionPolynomial.value v terms)^2 := by
  dsimp only [Checked] at h
  rw [CompactSectionHeight.invariants_eq,CompactSectionHeight.evaluate_eq_det _ _ _ ha,
    total_eq,zero_add,← ExactDeterminant.evaluateFast_eq_det] at h
  exact ReducedHeightValue.eliminant_eq_of_reduced _ _ _ h.1 h.2

set_option maxRecDepth 96000
set_option maxHeartbeats 0
set_option Elab.async false
set_option trace.profiler true
set_option profiler.threshold 100

private def axes0 : Fin 6 → Fin 13 := ![5, 1, 2, 3, 4, 0]

theorem row0_38 : Checked 0 axes0 ![1, 7, 35, 175, 1225, 8575] 38 (SixSectionData.terms 0) := by decide +kernel

theorem row0_40 : Checked 0 axes0 ![1, 7, 35, 175, 1225, 8575] 40 (SixSectionData.terms 0) := by decide +kernel

private def axes1 : Fin 6 → Fin 13 := ![0, 1, 2, 3, 4, 7]

theorem row1_38 : Checked 1 axes1 ![1, 5, 25, 125, 875, 6125] 38 (SixSectionData.terms 1) := by decide +kernel

theorem row1_40 : Checked 1 axes1 ![1, 5, 25, 125, 875, 6125] 40 (SixSectionData.terms 1) := by decide +kernel

private def axes2 : Fin 6 → Fin 13 := ![0, 1, 2, 3, 4, 9]

theorem row2_38 : Checked 3 axes2 ![1, 5, 25, 125, 875, 6125] 38 (SixSectionData.terms 2) := by decide +kernel

theorem row2_40 : Checked 3 axes2 ![1, 5, 25, 125, 875, 6125] 40 (SixSectionData.terms 2) := by decide +kernel

private def axes3 : Fin 6 → Fin 13 := ![0, 1, 2, 3, 4, 10]

theorem row3_38 : Checked 4 axes3 ![1, 5, 25, 125, 875, 6125] 38 (SixSectionData.terms 3) := by decide +kernel

theorem row3_40 : Checked 4 axes3 ![1, 5, 25, 125, 875, 6125] 40 (SixSectionData.terms 3) := by decide +kernel

private def axes4 : Fin 6 → Fin 13 := ![0, 1, 2, 3, 7, 8]

theorem row4_38 : Checked 2 axes4 ![1, 5, 25, 125, 875, 4375] 38 (SixSectionData.terms 4) := by decide +kernel

theorem row4_40 : Checked 2 axes4 ![1, 5, 25, 125, 875, 4375] 40 (SixSectionData.terms 4) := by decide +kernel

private def axes5 : Fin 6 → Fin 13 := ![0, 1, 2, 3, 7, 9]

theorem row5_38 : Checked 3 axes5 ![1, 5, 25, 125, 875, 4375] 38 (SixSectionData.terms 5) := by decide +kernel

theorem row5_40 : Checked 3 axes5 ![1, 5, 25, 125, 875, 4375] 40 (SixSectionData.terms 5) := by decide +kernel

private def axes6 : Fin 6 → Fin 13 := ![0, 1, 2, 3, 7, 10]

theorem row6_38 : Checked 4 axes6 ![1, 5, 25, 125, 875, 4375] 38 (SixSectionData.terms 6) := by decide +kernel

theorem row6_40 : Checked 4 axes6 ![1, 5, 25, 125, 875, 4375] 40 (SixSectionData.terms 6) := by decide +kernel

private def axes7 : Fin 6 → Fin 13 := ![0, 1, 2, 3, 8, 10]

theorem row7_38 : Checked 4 axes7 ![1, 5, 25, 125, 875, 4375] 38 (SixSectionData.terms 7) := by decide +kernel

theorem row7_40 : Checked 4 axes7 ![1, 5, 25, 125, 875, 4375] 40 (SixSectionData.terms 7) := by decide +kernel

private def axes8 : Fin 6 → Fin 13 := ![0, 1, 2, 7, 8, 9]

theorem row8_38 : Checked 3 axes8 ![1, 5, 25, 125, 625, 3125] 38 (SixSectionData.terms 8) := by decide +kernel

theorem row8_40 : Checked 3 axes8 ![1, 5, 25, 125, 625, 3125] 40 (SixSectionData.terms 8) := by decide +kernel

private def axes9 : Fin 6 → Fin 13 := ![0, 1, 2, 7, 9, 11]

theorem row9_38 : Checked 5 axes9 ![1, 5, 25, 125, 625, 3125] 38 (SixSectionData.terms 9) := by decide +kernel

theorem row9_40 : Checked 5 axes9 ![1, 5, 25, 125, 625, 3125] 40 (SixSectionData.terms 9) := by decide +kernel

private def axes10 : Fin 6 → Fin 13 := ![0, 1, 2, 7, 9, 12]

theorem row10_38 : Checked 6 axes10 ![1, 5, 25, 125, 625, 3125] 38 (SixSectionData.terms 10) := by decide +kernel

theorem row10_40 : Checked 6 axes10 ![1, 5, 25, 125, 625, 3125] 40 (SixSectionData.terms 10) := by decide +kernel

private def axes11 : Fin 6 → Fin 13 := ![6, 1, 3, 4, 5, 0]

theorem row11_38 : Checked 0 axes11 ![1, 7, 35, 245, 1715, 12005] 38 (SixSectionData.terms 11) := by decide +kernel

theorem row11_40 : Checked 0 axes11 ![1, 7, 35, 245, 1715, 12005] 40 (SixSectionData.terms 11) := by decide +kernel

private def axes12 : Fin 6 → Fin 13 := ![0, 1, 3, 4, 5, 7]

theorem row12_38 : Checked 1 axes12 ![1, 5, 25, 175, 1225, 8575] 38 (SixSectionData.terms 12) := by decide +kernel

theorem row12_40 : Checked 1 axes12 ![1, 5, 25, 175, 1225, 8575] 40 (SixSectionData.terms 12) := by decide +kernel

private def axes13 : Fin 6 → Fin 13 := ![0, 1, 3, 4, 5, 8]

theorem row13_38 : Checked 2 axes13 ![1, 5, 25, 175, 1225, 8575] 38 (SixSectionData.terms 13) := by decide +kernel

theorem row13_40 : Checked 2 axes13 ![1, 5, 25, 175, 1225, 8575] 40 (SixSectionData.terms 13) := by decide +kernel

private def axes14 : Fin 6 → Fin 13 := ![0, 1, 3, 4, 5, 9]

theorem row14_38 : Checked 3 axes14 ![1, 5, 25, 175, 1225, 8575] 38 (SixSectionData.terms 14) := by decide +kernel

theorem row14_40 : Checked 3 axes14 ![1, 5, 25, 175, 1225, 8575] 40 (SixSectionData.terms 14) := by decide +kernel

private def axes15 : Fin 6 → Fin 13 := ![0, 1, 3, 4, 5, 10]

theorem row15_38 : Checked 4 axes15 ![1, 5, 25, 175, 1225, 8575] 38 (SixSectionData.terms 15) := by decide +kernel

theorem row15_40 : Checked 4 axes15 ![1, 5, 25, 175, 1225, 8575] 40 (SixSectionData.terms 15) := by decide +kernel

private def axes16 : Fin 6 → Fin 13 := ![0, 1, 3, 4, 7, 8]

theorem row16_38 : Checked 2 axes16 ![1, 5, 25, 175, 1225, 6125] 38 (SixSectionData.terms 16) := by decide +kernel

theorem row16_40 : Checked 2 axes16 ![1, 5, 25, 175, 1225, 6125] 40 (SixSectionData.terms 16) := by decide +kernel

private def axes17 : Fin 6 → Fin 13 := ![0, 1, 3, 4, 7, 9]

theorem row17_38 : Checked 3 axes17 ![1, 5, 25, 175, 1225, 6125] 38 (SixSectionData.terms 17) := by decide +kernel

theorem row17_40 : Checked 3 axes17 ![1, 5, 25, 175, 1225, 6125] 40 (SixSectionData.terms 17) := by decide +kernel

private def axes18 : Fin 6 → Fin 13 := ![0, 1, 3, 4, 7, 10]

theorem row18_38 : Checked 4 axes18 ![1, 5, 25, 175, 1225, 6125] 38 (SixSectionData.terms 18) := by decide +kernel

theorem row18_40 : Checked 4 axes18 ![1, 5, 25, 175, 1225, 6125] 40 (SixSectionData.terms 18) := by decide +kernel

private def axes19 : Fin 6 → Fin 13 := ![0, 1, 3, 4, 7, 11]

theorem row19_38 : Checked 5 axes19 ![1, 5, 25, 175, 1225, 6125] 38 (SixSectionData.terms 19) := by decide +kernel

theorem row19_40 : Checked 5 axes19 ![1, 5, 25, 175, 1225, 6125] 40 (SixSectionData.terms 19) := by decide +kernel

private def axes20 : Fin 6 → Fin 13 := ![0, 1, 3, 4, 7, 12]

theorem row20_38 : Checked 6 axes20 ![1, 5, 25, 175, 1225, 6125] 38 (SixSectionData.terms 20) := by decide +kernel

theorem row20_40 : Checked 6 axes20 ![1, 5, 25, 175, 1225, 6125] 40 (SixSectionData.terms 20) := by decide +kernel

private def axes21 : Fin 6 → Fin 13 := ![0, 1, 3, 4, 9, 10]

theorem row21_38 : Checked 4 axes21 ![1, 5, 25, 175, 1225, 6125] 38 (SixSectionData.terms 21) := by decide +kernel

theorem row21_40 : Checked 4 axes21 ![1, 5, 25, 175, 1225, 6125] 40 (SixSectionData.terms 21) := by decide +kernel

private def axes22 : Fin 6 → Fin 13 := ![0, 1, 3, 4, 9, 11]

theorem row22_38 : Checked 5 axes22 ![1, 5, 25, 175, 1225, 6125] 38 (SixSectionData.terms 22) := by decide +kernel

theorem row22_40 : Checked 5 axes22 ![1, 5, 25, 175, 1225, 6125] 40 (SixSectionData.terms 22) := by decide +kernel

private def axes23 : Fin 6 → Fin 13 := ![0, 1, 3, 4, 10, 11]

theorem row23_38 : Checked 5 axes23 ![1, 5, 25, 175, 1225, 6125] 38 (SixSectionData.terms 23) := by decide +kernel

theorem row23_40 : Checked 5 axes23 ![1, 5, 25, 175, 1225, 6125] 40 (SixSectionData.terms 23) := by decide +kernel

private def axes24 : Fin 6 → Fin 13 := ![0, 1, 3, 4, 11, 12]

theorem row24_38 : Checked 6 axes24 ![1, 5, 25, 175, 1225, 6125] 38 (SixSectionData.terms 24) := by decide +kernel

theorem row24_40 : Checked 6 axes24 ![1, 5, 25, 175, 1225, 6125] 40 (SixSectionData.terms 24) := by decide +kernel

private def axes25 : Fin 6 → Fin 13 := ![0, 1, 3, 6, 7, 8]

theorem row25_38 : Checked 2 axes25 ![1, 5, 25, 175, 1225, 6125] 38 (SixSectionData.terms 25) := by decide +kernel

theorem row25_40 : Checked 2 axes25 ![1, 5, 25, 175, 1225, 6125] 40 (SixSectionData.terms 25) := by decide +kernel

private def axes26 : Fin 6 → Fin 13 := ![0, 1, 3, 6, 7, 9]

theorem row26_38 : Checked 3 axes26 ![1, 5, 25, 175, 1225, 6125] 38 (SixSectionData.terms 26) := by decide +kernel

theorem row26_40 : Checked 3 axes26 ![1, 5, 25, 175, 1225, 6125] 40 (SixSectionData.terms 26) := by decide +kernel

private def axes27 : Fin 6 → Fin 13 := ![0, 1, 3, 6, 8, 9]

theorem row27_38 : Checked 3 axes27 ![1, 5, 25, 175, 1225, 6125] 38 (SixSectionData.terms 27) := by decide +kernel

theorem row27_40 : Checked 3 axes27 ![1, 5, 25, 175, 1225, 6125] 40 (SixSectionData.terms 27) := by decide +kernel

private def axes28 : Fin 6 → Fin 13 := ![0, 1, 3, 6, 9, 10]

theorem row28_38 : Checked 4 axes28 ![1, 5, 25, 175, 1225, 6125] 38 (SixSectionData.terms 28) := by decide +kernel

theorem row28_40 : Checked 4 axes28 ![1, 5, 25, 175, 1225, 6125] 40 (SixSectionData.terms 28) := by decide +kernel

private def axes29 : Fin 6 → Fin 13 := ![0, 1, 3, 6, 9, 11]

theorem row29_38 : Checked 5 axes29 ![1, 5, 25, 175, 1225, 6125] 38 (SixSectionData.terms 29) := by decide +kernel

theorem row29_40 : Checked 5 axes29 ![1, 5, 25, 175, 1225, 6125] 40 (SixSectionData.terms 29) := by decide +kernel

private def axes30 : Fin 6 → Fin 13 := ![0, 1, 3, 6, 9, 12]

theorem row30_38 : Checked 6 axes30 ![1, 5, 25, 175, 1225, 6125] 38 (SixSectionData.terms 30) := by decide +kernel

theorem row30_40 : Checked 6 axes30 ![1, 5, 25, 175, 1225, 6125] 40 (SixSectionData.terms 30) := by decide +kernel

private def axes31 : Fin 6 → Fin 13 := ![0, 1, 3, 7, 8, 9]

theorem row31_38 : Checked 3 axes31 ![1, 5, 25, 175, 875, 4375] 38 (SixSectionData.terms 31) := by decide +kernel

theorem row31_40 : Checked 3 axes31 ![1, 5, 25, 175, 875, 4375] 40 (SixSectionData.terms 31) := by decide +kernel

private def axes32 : Fin 6 → Fin 13 := ![0, 1, 3, 7, 8, 10]

theorem row32_38 : Checked 4 axes32 ![1, 5, 25, 175, 875, 4375] 38 (SixSectionData.terms 32) := by decide +kernel

theorem row32_40 : Checked 4 axes32 ![1, 5, 25, 175, 875, 4375] 40 (SixSectionData.terms 32) := by decide +kernel

private def axes33 : Fin 6 → Fin 13 := ![0, 1, 3, 7, 9, 10]

theorem row33_38 : Checked 4 axes33 ![1, 5, 25, 175, 875, 4375] 38 (SixSectionData.terms 33) := by decide +kernel

theorem row33_40 : Checked 4 axes33 ![1, 5, 25, 175, 875, 4375] 40 (SixSectionData.terms 33) := by decide +kernel

private def axes34 : Fin 6 → Fin 13 := ![0, 1, 3, 7, 9, 11]

theorem row34_38 : Checked 5 axes34 ![1, 5, 25, 175, 875, 4375] 38 (SixSectionData.terms 34) := by decide +kernel

theorem row34_40 : Checked 5 axes34 ![1, 5, 25, 175, 875, 4375] 40 (SixSectionData.terms 34) := by decide +kernel

private def axes35 : Fin 6 → Fin 13 := ![0, 1, 3, 7, 9, 12]

theorem row35_38 : Checked 6 axes35 ![1, 5, 25, 175, 875, 4375] 38 (SixSectionData.terms 35) := by decide +kernel

theorem row35_40 : Checked 6 axes35 ![1, 5, 25, 175, 875, 4375] 40 (SixSectionData.terms 35) := by decide +kernel

private def axes36 : Fin 6 → Fin 13 := ![0, 1, 3, 7, 10, 12]

theorem row36_38 : Checked 6 axes36 ![1, 5, 25, 175, 875, 4375] 38 (SixSectionData.terms 36) := by decide +kernel

theorem row36_40 : Checked 6 axes36 ![1, 5, 25, 175, 875, 4375] 40 (SixSectionData.terms 36) := by decide +kernel

private def axes37 : Fin 6 → Fin 13 := ![0, 1, 3, 8, 9, 10]

theorem row37_38 : Checked 4 axes37 ![1, 5, 25, 175, 875, 4375] 38 (SixSectionData.terms 37) := by decide +kernel

theorem row37_40 : Checked 4 axes37 ![1, 5, 25, 175, 875, 4375] 40 (SixSectionData.terms 37) := by decide +kernel

private def axes38 : Fin 6 → Fin 13 := ![0, 1, 3, 8, 9, 11]

theorem row38_38 : Checked 5 axes38 ![1, 5, 25, 175, 875, 4375] 38 (SixSectionData.terms 38) := by decide +kernel

theorem row38_40 : Checked 5 axes38 ![1, 5, 25, 175, 875, 4375] 40 (SixSectionData.terms 38) := by decide +kernel

private def axes39 : Fin 6 → Fin 13 := ![0, 1, 3, 8, 9, 12]

theorem row39_38 : Checked 6 axes39 ![1, 5, 25, 175, 875, 4375] 38 (SixSectionData.terms 39) := by decide +kernel

theorem row39_40 : Checked 6 axes39 ![1, 5, 25, 175, 875, 4375] 40 (SixSectionData.terms 39) := by decide +kernel

private def axes40 : Fin 6 → Fin 13 := ![0, 1, 3, 8, 10, 12]

theorem row40_38 : Checked 6 axes40 ![1, 5, 25, 175, 875, 4375] 38 (SixSectionData.terms 40) := by decide +kernel

theorem row40_40 : Checked 6 axes40 ![1, 5, 25, 175, 875, 4375] 40 (SixSectionData.terms 40) := by decide +kernel

private def axes41 : Fin 6 → Fin 13 := ![0, 1, 3, 9, 10, 11]

theorem row41_38 : Checked 5 axes41 ![1, 5, 25, 175, 875, 4375] 38 (SixSectionData.terms 41) := by decide +kernel

theorem row41_40 : Checked 5 axes41 ![1, 5, 25, 175, 875, 4375] 40 (SixSectionData.terms 41) := by decide +kernel

private def axes42 : Fin 6 → Fin 13 := ![0, 1, 3, 9, 10, 12]

theorem row42_38 : Checked 6 axes42 ![1, 5, 25, 175, 875, 4375] 38 (SixSectionData.terms 42) := by decide +kernel

theorem row42_40 : Checked 6 axes42 ![1, 5, 25, 175, 875, 4375] 40 (SixSectionData.terms 42) := by decide +kernel

private def axes43 : Fin 6 → Fin 13 := ![0, 1, 7, 8, 9, 10]

theorem row43_38 : Checked 4 axes43 ![1, 5, 25, 125, 625, 3125] 38 (SixSectionData.terms 43) := by decide +kernel

theorem row43_40 : Checked 4 axes43 ![1, 5, 25, 125, 625, 3125] 40 (SixSectionData.terms 43) := by decide +kernel

private def axes44 : Fin 6 → Fin 13 := ![0, 1, 7, 8, 9, 11]

theorem row44_38 : Checked 5 axes44 ![1, 5, 25, 125, 625, 3125] 38 (SixSectionData.terms 44) := by decide +kernel

theorem row44_40 : Checked 5 axes44 ![1, 5, 25, 125, 625, 3125] 40 (SixSectionData.terms 44) := by decide +kernel

private def axes45 : Fin 6 → Fin 13 := ![0, 1, 7, 9, 10, 11]

theorem row45_38 : Checked 5 axes45 ![1, 5, 25, 125, 625, 3125] 38 (SixSectionData.terms 45) := by decide +kernel

theorem row45_40 : Checked 5 axes45 ![1, 5, 25, 125, 625, 3125] 40 (SixSectionData.terms 45) := by decide +kernel

private def axes46 : Fin 6 → Fin 13 := ![0, 1, 9, 10, 11, 12]

theorem row46_38 : Checked 6 axes46 ![1, 5, 25, 125, 625, 3125] 38 (SixSectionData.terms 46) := by decide +kernel

theorem row46_40 : Checked 6 axes46 ![1, 5, 25, 125, 625, 3125] 40 (SixSectionData.terms 46) := by decide +kernel

private def axes48 : Fin 6 → Fin 13 := ![0, 3, 4, 5, 6, 9]

theorem row48_38 : Checked 3 axes48 ![1, 5, 35, 245, 1715, 12005] 38 (SixSectionData.terms 48) := by decide +kernel

theorem row48_40 : Checked 3 axes48 ![1, 5, 35, 245, 1715, 12005] 40 (SixSectionData.terms 48) := by decide +kernel

private def axes50 : Fin 6 → Fin 13 := ![0, 3, 4, 5, 7, 9]

theorem row50_38 : Checked 3 axes50 ![1, 5, 35, 245, 1715, 8575] 38 (SixSectionData.terms 50) := by decide +kernel

theorem row50_40 : Checked 3 axes50 ![1, 5, 35, 245, 1715, 8575] 40 (SixSectionData.terms 50) := by decide +kernel

private def axes51 : Fin 6 → Fin 13 := ![0, 3, 4, 5, 7, 10]

theorem row51_38 : Checked 4 axes51 ![1, 5, 35, 245, 1715, 8575] 38 (SixSectionData.terms 51) := by decide +kernel

theorem row51_40 : Checked 4 axes51 ![1, 5, 35, 245, 1715, 8575] 40 (SixSectionData.terms 51) := by decide +kernel

private def axes54 : Fin 6 → Fin 13 := ![0, 3, 4, 5, 8, 9]

theorem row54_38 : Checked 3 axes54 ![1, 5, 35, 245, 1715, 8575] 38 (SixSectionData.terms 54) := by decide +kernel

theorem row54_40 : Checked 3 axes54 ![1, 5, 35, 245, 1715, 8575] 40 (SixSectionData.terms 54) := by decide +kernel

private def axes55 : Fin 6 → Fin 13 := ![0, 3, 4, 5, 8, 10]

theorem row55_38 : Checked 4 axes55 ![1, 5, 35, 245, 1715, 8575] 38 (SixSectionData.terms 55) := by decide +kernel

theorem row55_40 : Checked 4 axes55 ![1, 5, 35, 245, 1715, 8575] 40 (SixSectionData.terms 55) := by decide +kernel

private def axes57 : Fin 6 → Fin 13 := ![0, 3, 4, 5, 9, 10]

theorem row57_38 : Checked 4 axes57 ![1, 5, 35, 245, 1715, 8575] 38 (SixSectionData.terms 57) := by decide +kernel

theorem row57_40 : Checked 4 axes57 ![1, 5, 35, 245, 1715, 8575] 40 (SixSectionData.terms 57) := by decide +kernel

private def axes58 : Fin 6 → Fin 13 := ![0, 3, 4, 7, 8, 9]

theorem row58_38 : Checked 3 axes58 ![1, 5, 35, 245, 1225, 6125] 38 (SixSectionData.terms 58) := by decide +kernel

theorem row58_40 : Checked 3 axes58 ![1, 5, 35, 245, 1225, 6125] 40 (SixSectionData.terms 58) := by decide +kernel

private def axes59 : Fin 6 → Fin 13 := ![0, 3, 4, 7, 8, 10]

theorem row59_38 : Checked 4 axes59 ![1, 5, 35, 245, 1225, 6125] 38 (SixSectionData.terms 59) := by decide +kernel

theorem row59_40 : Checked 4 axes59 ![1, 5, 35, 245, 1225, 6125] 40 (SixSectionData.terms 59) := by decide +kernel

private def axes61 : Fin 6 → Fin 13 := ![0, 3, 4, 7, 9, 10]

theorem row61_38 : Checked 4 axes61 ![1, 5, 35, 245, 1225, 6125] 38 (SixSectionData.terms 61) := by decide +kernel

theorem row61_40 : Checked 4 axes61 ![1, 5, 35, 245, 1225, 6125] 40 (SixSectionData.terms 61) := by decide +kernel

private def axes62 : Fin 6 → Fin 13 := ![0, 3, 4, 7, 9, 11]

theorem row62_38 : Checked 5 axes62 ![1, 5, 35, 245, 1225, 6125] 38 (SixSectionData.terms 62) := by decide +kernel

theorem row62_40 : Checked 5 axes62 ![1, 5, 35, 245, 1225, 6125] 40 (SixSectionData.terms 62) := by decide +kernel

private def axes63 : Fin 6 → Fin 13 := ![0, 3, 4, 7, 9, 12]

theorem row63_38 : Checked 6 axes63 ![1, 5, 35, 245, 1225, 6125] 38 (SixSectionData.terms 63) := by decide +kernel

theorem row63_40 : Checked 6 axes63 ![1, 5, 35, 245, 1225, 6125] 40 (SixSectionData.terms 63) := by decide +kernel

private def axes64 : Fin 6 → Fin 13 := ![0, 3, 4, 7, 10, 11]

theorem row64_38 : Checked 5 axes64 ![1, 5, 35, 245, 1225, 6125] 38 (SixSectionData.terms 64) := by decide +kernel

theorem row64_40 : Checked 5 axes64 ![1, 5, 35, 245, 1225, 6125] 40 (SixSectionData.terms 64) := by decide +kernel

private def axes65 : Fin 6 → Fin 13 := ![0, 3, 4, 7, 10, 12]

theorem row65_38 : Checked 6 axes65 ![1, 5, 35, 245, 1225, 6125] 38 (SixSectionData.terms 65) := by decide +kernel

theorem row65_40 : Checked 6 axes65 ![1, 5, 35, 245, 1225, 6125] 40 (SixSectionData.terms 65) := by decide +kernel

private def axes66 : Fin 6 → Fin 13 := ![0, 3, 5, 7, 8, 9]

theorem row66_38 : Checked 3 axes66 ![1, 5, 35, 245, 1225, 6125] 38 (SixSectionData.terms 66) := by decide +kernel

theorem row66_40 : Checked 3 axes66 ![1, 5, 35, 245, 1225, 6125] 40 (SixSectionData.terms 66) := by decide +kernel

private def axes69 : Fin 6 → Fin 13 := ![0, 3, 5, 7, 9, 10]

theorem row69_38 : Checked 4 axes69 ![1, 5, 35, 245, 1225, 6125] 38 (SixSectionData.terms 69) := by decide +kernel

theorem row69_40 : Checked 4 axes69 ![1, 5, 35, 245, 1225, 6125] 40 (SixSectionData.terms 69) := by decide +kernel

private def axes70 : Fin 6 → Fin 13 := ![0, 3, 5, 7, 9, 11]

theorem row70_38 : Checked 5 axes70 ![1, 5, 35, 245, 1225, 6125] 38 (SixSectionData.terms 70) := by decide +kernel

theorem row70_40 : Checked 5 axes70 ![1, 5, 35, 245, 1225, 6125] 40 (SixSectionData.terms 70) := by decide +kernel

private def axes71 : Fin 6 → Fin 13 := ![0, 3, 5, 7, 9, 12]

theorem row71_38 : Checked 6 axes71 ![1, 5, 35, 245, 1225, 6125] 38 (SixSectionData.terms 71) := by decide +kernel

theorem row71_40 : Checked 6 axes71 ![1, 5, 35, 245, 1225, 6125] 40 (SixSectionData.terms 71) := by decide +kernel

private def axes72 : Fin 6 → Fin 13 := ![0, 3, 5, 7, 10, 11]

theorem row72_38 : Checked 5 axes72 ![1, 5, 35, 245, 1225, 6125] 38 (SixSectionData.terms 72) := by decide +kernel

theorem row72_40 : Checked 5 axes72 ![1, 5, 35, 245, 1225, 6125] 40 (SixSectionData.terms 72) := by decide +kernel

private def axes73 : Fin 6 → Fin 13 := ![0, 3, 5, 7, 10, 12]

theorem row73_38 : Checked 6 axes73 ![1, 5, 35, 245, 1225, 6125] 38 (SixSectionData.terms 73) := by decide +kernel

theorem row73_40 : Checked 6 axes73 ![1, 5, 35, 245, 1225, 6125] 40 (SixSectionData.terms 73) := by decide +kernel

private def axes75 : Fin 6 → Fin 13 := ![0, 3, 5, 9, 10, 11]

theorem row75_38 : Checked 5 axes75 ![1, 5, 35, 245, 1225, 6125] 38 (SixSectionData.terms 75) := by decide +kernel

theorem row75_40 : Checked 5 axes75 ![1, 5, 35, 245, 1225, 6125] 40 (SixSectionData.terms 75) := by decide +kernel

private def axes76 : Fin 6 → Fin 13 := ![0, 3, 5, 9, 10, 12]

theorem row76_38 : Checked 6 axes76 ![1, 5, 35, 245, 1225, 6125] 38 (SixSectionData.terms 76) := by decide +kernel

theorem row76_40 : Checked 6 axes76 ![1, 5, 35, 245, 1225, 6125] 40 (SixSectionData.terms 76) := by decide +kernel

private def axes77 : Fin 6 → Fin 13 := ![0, 3, 5, 9, 11, 12]

theorem row77_38 : Checked 6 axes77 ![1, 5, 35, 245, 1225, 6125] 38 (SixSectionData.terms 77) := by decide +kernel

theorem row77_40 : Checked 6 axes77 ![1, 5, 35, 245, 1225, 6125] 40 (SixSectionData.terms 77) := by decide +kernel

private def axes78 : Fin 6 → Fin 13 := ![0, 3, 7, 8, 9, 10]

theorem row78_38 : Checked 4 axes78 ![1, 5, 35, 175, 875, 4375] 38 (SixSectionData.terms 78) := by decide +kernel

theorem row78_40 : Checked 4 axes78 ![1, 5, 35, 175, 875, 4375] 40 (SixSectionData.terms 78) := by decide +kernel

private def axes79 : Fin 6 → Fin 13 := ![0, 3, 7, 8, 9, 11]

theorem row79_38 : Checked 5 axes79 ![1, 5, 35, 175, 875, 4375] 38 (SixSectionData.terms 79) := by decide +kernel

theorem row79_40 : Checked 5 axes79 ![1, 5, 35, 175, 875, 4375] 40 (SixSectionData.terms 79) := by decide +kernel

private def axes80 : Fin 6 → Fin 13 := ![0, 3, 7, 8, 9, 12]

theorem row80_38 : Checked 6 axes80 ![1, 5, 35, 175, 875, 4375] 38 (SixSectionData.terms 80) := by decide +kernel

theorem row80_40 : Checked 6 axes80 ![1, 5, 35, 175, 875, 4375] 40 (SixSectionData.terms 80) := by decide +kernel

private def axes81 : Fin 6 → Fin 13 := ![0, 3, 7, 8, 10, 11]

theorem row81_38 : Checked 5 axes81 ![1, 5, 35, 175, 875, 4375] 38 (SixSectionData.terms 81) := by decide +kernel

theorem row81_40 : Checked 5 axes81 ![1, 5, 35, 175, 875, 4375] 40 (SixSectionData.terms 81) := by decide +kernel

private def axes82 : Fin 6 → Fin 13 := ![0, 3, 7, 8, 10, 12]

theorem row82_38 : Checked 6 axes82 ![1, 5, 35, 175, 875, 4375] 38 (SixSectionData.terms 82) := by decide +kernel

theorem row82_40 : Checked 6 axes82 ![1, 5, 35, 175, 875, 4375] 40 (SixSectionData.terms 82) := by decide +kernel

private def axes84 : Fin 6 → Fin 13 := ![0, 3, 7, 9, 10, 11]

theorem row84_38 : Checked 5 axes84 ![1, 5, 35, 175, 875, 4375] 38 (SixSectionData.terms 84) := by decide +kernel

theorem row84_40 : Checked 5 axes84 ![1, 5, 35, 175, 875, 4375] 40 (SixSectionData.terms 84) := by decide +kernel

private def axes85 : Fin 6 → Fin 13 := ![0, 3, 7, 9, 10, 12]

theorem row85_38 : Checked 6 axes85 ![1, 5, 35, 175, 875, 4375] 38 (SixSectionData.terms 85) := by decide +kernel

theorem row85_40 : Checked 6 axes85 ![1, 5, 35, 175, 875, 4375] 40 (SixSectionData.terms 85) := by decide +kernel

private def axes86 : Fin 6 → Fin 13 := ![0, 3, 8, 9, 10, 12]

theorem row86_38 : Checked 6 axes86 ![1, 5, 35, 175, 875, 4375] 38 (SixSectionData.terms 86) := by decide +kernel

theorem row86_40 : Checked 6 axes86 ![1, 5, 35, 175, 875, 4375] 40 (SixSectionData.terms 86) := by decide +kernel

private def axes87 : Fin 6 → Fin 13 := ![0, 7, 8, 9, 10, 11]

theorem row87_38 : Checked 5 axes87 ![1, 5, 25, 125, 625, 3125] 38 (SixSectionData.terms 87) := by decide +kernel

theorem row87_40 : Checked 5 axes87 ![1, 5, 25, 125, 625, 3125] 40 (SixSectionData.terms 87) := by decide +kernel

private def axes88 : Fin 6 → Fin 13 := ![0, 7, 8, 9, 11, 12]

theorem row88_38 : Checked 6 axes88 ![1, 5, 25, 125, 625, 3125] 38 (SixSectionData.terms 88) := by decide +kernel

theorem row88_40 : Checked 6 axes88 ![1, 5, 25, 125, 625, 3125] 40 (SixSectionData.terms 88) := by decide +kernel

private def axes93 : Fin 6 → Fin 13 := ![3, 4, 5, 7, 9, 11]

theorem row93_38 : Checked 5 axes93 ![1, 7, 49, 343, 1715, 8575] 38 (SixSectionData.terms 93) := by decide +kernel

theorem row93_40 : Checked 5 axes93 ![1, 7, 49, 343, 1715, 8575] 40 (SixSectionData.terms 93) := by decide +kernel

private def axes94 : Fin 6 → Fin 13 := ![3, 4, 5, 7, 9, 12]

theorem row94_38 : Checked 6 axes94 ![1, 7, 49, 343, 1715, 8575] 38 (SixSectionData.terms 94) := by decide +kernel

theorem row94_40 : Checked 6 axes94 ![1, 7, 49, 343, 1715, 8575] 40 (SixSectionData.terms 94) := by decide +kernel

private def axes95 : Fin 6 → Fin 13 := ![3, 4, 5, 7, 10, 12]

theorem row95_38 : Checked 6 axes95 ![1, 7, 49, 343, 1715, 8575] 38 (SixSectionData.terms 95) := by decide +kernel

theorem row95_40 : Checked 6 axes95 ![1, 7, 49, 343, 1715, 8575] 40 (SixSectionData.terms 95) := by decide +kernel

private def axes96 : Fin 6 → Fin 13 := ![3, 4, 5, 8, 9, 11]

theorem row96_38 : Checked 5 axes96 ![1, 7, 49, 343, 1715, 8575] 38 (SixSectionData.terms 96) := by decide +kernel

theorem row96_40 : Checked 5 axes96 ![1, 7, 49, 343, 1715, 8575] 40 (SixSectionData.terms 96) := by decide +kernel

private def axes98 : Fin 6 → Fin 13 := ![3, 4, 7, 8, 9, 11]

theorem row98_38 : Checked 5 axes98 ![1, 7, 49, 245, 1225, 6125] 38 (SixSectionData.terms 98) := by decide +kernel

theorem row98_40 : Checked 5 axes98 ![1, 7, 49, 245, 1225, 6125] 40 (SixSectionData.terms 98) := by decide +kernel

private def axes99 : Fin 6 → Fin 13 := ![3, 4, 7, 9, 10, 11]

theorem row99_38 : Checked 5 axes99 ![1, 7, 49, 245, 1225, 6125] 38 (SixSectionData.terms 99) := by decide +kernel

theorem row99_40 : Checked 5 axes99 ![1, 7, 49, 245, 1225, 6125] 40 (SixSectionData.terms 99) := by decide +kernel

private def axes100 : Fin 6 → Fin 13 := ![3, 4, 7, 9, 10, 12]

theorem row100_38 : Checked 6 axes100 ![1, 7, 49, 245, 1225, 6125] 38 (SixSectionData.terms 100) := by decide +kernel

theorem row100_40 : Checked 6 axes100 ![1, 7, 49, 245, 1225, 6125] 40 (SixSectionData.terms 100) := by decide +kernel

private def axes101 : Fin 6 → Fin 13 := ![3, 7, 8, 9, 10, 11]

theorem row101_38 : Checked 5 axes101 ![1, 7, 35, 175, 875, 4375] 38 (SixSectionData.terms 101) := by decide +kernel

theorem row101_40 : Checked 5 axes101 ![1, 7, 35, 175, 875, 4375] 40 (SixSectionData.terms 101) := by decide +kernel

private def axes102 : Fin 6 → Fin 13 := ![7, 8, 9, 10, 11, 12]

theorem row102_38 : Checked 6 axes102 ![1, 5, 25, 125, 625, 3125] 38 (SixSectionData.terms 102) := by decide +kernel

theorem row102_40 : Checked 6 axes102 ![1, 5, 25, 125, 625, 3125] 40 (SixSectionData.terms 102) := by decide +kernel

end OMA.MDO4.CompactSectionRowsValues
