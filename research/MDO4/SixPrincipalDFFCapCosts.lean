import MDO4.SixPrincipalDFFCapChart
import MDO4.SixPrincipalDFFCapData
import MDO4.ProjectiveSection

/-! Check the polynomial generators on the enlarged strict unitary budget. -/
namespace OMA.MDO4.SixPrincipalDFFCapCosts

open scoped Matrix
open SectionExpression (Expr)
open SectionPolynomial (Term value)
open LaurentSection (Represents scalarProduct)
open SixPrincipalDFFCapParameters (Costs pivotFirst enlarged)
open SixPrincipalDFFCapChart (chart clearing clearing_pos)
open SixPrincipalDFFCapData (quotient boundaryFour boundaryThree costs costDegree)
open FiveChamberCertificate (constant coordinate sub sub_value constant_value coordinate_value)
open FiveChamberCoordinates (power power_value)

local infixl:65 " +ₑ " => Expr.add
local infixl:65 " -ₑ " => sub
local infixl:70 " *ₑ " => Expr.mul

private def dff (a f g : Expr 6) : Expr 6 :=
  let one := constant 1
  (one+ₑf)*ₑ(one+ₑg)+ₑa*ₑ(one-ₑf*ₑg)

private def spectral (a f g : Expr 6) : Expr 6 :=
  let one := constant 1
  let a2 := power a 2
  one+ₑa+ₑ(one+ₑa+ₑa2)*ₑ(f+ₑg)+ₑ(one+ₑa-ₑconstant 2*ₑa2)*ₑf*ₑg

private def formula (i : Fin 13) : Expr 6 :=
  let a := coordinate 0
  let t := coordinate 1
  let v := coordinate 2
  let y := coordinate 3
  let f := coordinate 4
  let g := coordinate 5
  let one := constant 1
  let δ := one+ₑa*ₑ(t+ₑv)
  let pair := power δ 2-ₑt*ₑv
  let pairSq := pair*ₑ(power δ 2+ₑt*ₑv)
  ![y+ₑf-ₑa*ₑy*ₑf,dff a f g,spectral a f g,dff a f (g+ₑy),spectral a f (g+ₑy),
    pairSq,(δ+ₑt)*ₑ(δ+ₑv)*ₑpair,pairSq*ₑpower (one+ₑf) 2*ₑ(one+ₑg),
    δ+ₑ(constant 2*ₑa-ₑone)*ₑt*ₑv,(one+ₑf)*ₑspectral a f g,pair,
    δ*ₑ(one+ₑa*ₑv)-ₑt*ₑv,δ*ₑ(one+ₑa*ₑt)-ₑt*ₑv] i

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem formula_check (i : Fin 13) :
    SectionExpression.checkMixedSlices ![4,4,4,1,2,1] 24 (.table (costs i)) (formula i) = true := by
  fin_cases i <;> decide +kernel

private theorem raw_cost_nonneg {x p : Fin 6 → ℝ} (h : Costs x p) (i : Fin 13) : 0 ≤ value p (costs i) := by
  have he := SectionExpression.value_eq_of_checkMixedSlices _ _ _ _ (formula_check i) p
  change value p (costs i) = (formula i).value p at he
  rw [he]
  let δ := 1+p 0*(p 1+p 2)
  have hp := h.nonneg
  have hδ : 0 < δ := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hp 0) (add_nonneg (hp 1) (hp 2)))
  have hOther : 0 ≤ δ^2+p 1*p 2 := add_nonneg (sq_nonneg _) (mul_nonneg (hp 1) (hp 2))
  have hPair := h.pair.le
  have hPairSq := mul_nonneg hPair hOther
  have hF : 0 ≤ 1+p 4 := add_nonneg zero_le_one (hp 4)
  have hG : 0 ≤ 1+p 5 := add_nonneg zero_le_one (hp 5)
  fin_cases i <;> simp [formula,dff,spectral,Expr.value,sub_value,constant_value,coordinate_value,
    power_value]
  · exact sub_nonneg.mp h.dff.joint_nonneg
  · exact h.dff.crossed_pos.le
  · exact h.dff.spectral_pos.le
  · exact h.dff.shifted_pos.le
  · exact h.dff.shifted_spectral_pos.le
  · exact hPairSq
  · exact mul_nonneg (mul_nonneg (add_nonneg hδ.le (hp 1)) (add_nonneg hδ.le (hp 2))) hPair
  · exact mul_nonneg (mul_nonneg hPairSq (sq_nonneg _)) hG
  · exact h.mixed.le
  · exact mul_nonneg hF h.dff.spectral_pos.le
  · exact sub_nonneg.mp hPair
  · exact sub_nonneg.mp h.first.le
  · exact sub_nonneg.mp h.second.le

def costScale (small : Bool) (i : Fin 13) : Fin 8 → ℕ := clearing (if small then costDegree i else 0) 0

def costExpr (small : Bool) (i : Fin 13) : Expr 6 :=
  LaurentSection.cleared (chart small true) (costScale small i) (costs i)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem costCheck (small : Bool) (i : Fin 13) :
    (costs i).all (fun t => decide (LaurentSection.termBound (chart small true) (costScale small i) t)) = true := by
  cases small <;> fin_cases i <;> decide +kernel

private theorem costBound (small : Bool) (i : Fin 13) :
    ∀ t ∈ costs i, LaurentSection.termBound (chart small true) (costScale small i) t := by
  simpa only [List.all_eq_true,decide_eq_true_eq] using costCheck small i

theorem cost_nonneg (small : Bool) {x p z : Fin 6 → ℝ} (h : Costs x p) (hz : ∀ i, 0 ≤ z i)
    (hp : Represents (chart small true) p z) (i : Fin 13) : 0 ≤ (costExpr small i).value z := by
  have hclear := clearing_pos small true (if small then costDegree i else 0) 0 z hz
  rw [costExpr,LaurentSection.cleared_value _ _ _ p z hp (costBound small i)]
  exact mul_nonneg hclear.le (raw_cost_nonneg h i)

private def fourIntoSix : Fin 4 ↪ Fin 6 := ⟨![0,3,4,5],by decide +kernel⟩
private def pivotIntoSix : Fin 6 ↪ Fin 6 := ⟨![2,0,1,3,4,5],by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem quotient_value (x : Fin 6 → ℝ) :
    value x (SixSectionData.terms 4) = (1+x 5)*value (pivotFirst x) quotient := by
  have hv := SectionExpression.value_eq_of_checkMixedSlices ![2,2,2,3,2,2] 28
    (.table (SixSectionData.terms 4))
    ((constant 1+ₑcoordinate 5)*ₑExpr.table (SectionEmbedding.liftTable pivotIntoSix quotient))
    (by decide +kernel) x
  simp only [Expr.value,constant_value,coordinate_value,Int.cast_one,SectionEmbedding.value_lift _ pivotIntoSix.injective] at hv
  have he : x ∘ pivotIntoSix = pivotFirst x := by
    funext i
    fin_cases i <;> rfl
  rwa [he] at hv

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem four_anchor_pos {x p : Fin 6 → ℝ} (h : Costs x p) : 0 < value p boundaryFour := by
  have hv := SectionExpression.value_eq_of_checkMixedSlices ![2,0,0,3,2,2] 24
    (.table (SectionEmbedding.liftTable fourIntoSix (FourSectionData.terms 28)))
    ((constant 1+ₑcoordinate 5)*ₑExpr.table boundaryFour) (by decide +kernel) p
  simp only [Expr.value,constant_value,coordinate_value,Int.cast_one,SectionEmbedding.value_lift _ fourIntoSix.injective] at hv
  have h0 : p ∘ fourIntoSix = (![p 0,p 3,p 4,p 5] : Fin 4 → ℝ) := by
    funext i
    fin_cases i <;> rfl
  rw [h0] at hv
  exact (mul_pos_iff_of_pos_left (by have := h.nonneg 5; positivity : 0 < 1+p 5)).1 (hv ▸ h.four)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem three_anchor_pos {x p : Fin 6 → ℝ} (h : Costs x p) (hx : ∀ i, 0 ≤ x i) :
    0 < value (pivotFirst x) boundaryThree := by
  let a : Expr 6 := coordinate 0
  let b : Expr 6 := coordinate 1
  let c : Expr 6 := coordinate 2
  let one : Expr 6 := constant 1
  let factor := constant 2*ₑa*ₑb*ₑc-ₑa*ₑb-ₑa*ₑc-ₑb*ₑc+ₑone
  let product := (one+ₑa)*ₑ(one+ₑb)*ₑ(one+ₑc)*ₑfactor
  have hv := SectionExpression.value_eq_of_checkMixedSlices ![2,2,2,0,0,0] 18
    (.table boundaryThree) product (by decide +kernel) (pivotFirst x)
  simp only [product,factor,a,b,c,one,Expr.value,constant_value,coordinate_value,sub_value,
    Int.cast_one,Int.cast_ofNat] at hv
  change value (pivotFirst x) boundaryThree =
    (1+x 2)*(1+x 0)*(1+x 1)*ThreeAxisPositivity.mixedFactor 0 (x 2) (x 0) (x 1) at hv
  rw [hv]
  have hpos (i : Fin 6) : 0 < 1+x i := add_pos_of_pos_of_nonneg zero_lt_one (hx i)
  exact mul_pos (mul_pos (mul_pos (hpos 2) (hpos 0)) (hpos 1)) h.principal

end OMA.MDO4.SixPrincipalDFFCapCosts
