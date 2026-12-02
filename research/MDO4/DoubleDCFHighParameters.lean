import MDO4.LaurentSection
import MDO4.FiveDFFCosts
import MDO4.SixCrossedCosts
import MDO4.SixSectionData

/-! Real parameters for the high region of the two-DCF six-axis section. -/
namespace OMA.MDO4.DoubleDCFHighParameters

open scoped BigOperators Matrix
open SectionExpression (Expr)
open LaurentSection (Chart Represents scalarProduct)
open FiveChamberCertificate (constant coordinate constant_value coordinate_value)
open FiveChamberCosts (joint crossed)
open FiveFractionalBudget (spectralDff)
open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost expectation exceptional)

private def delta (z : Fin 6 → ℝ) : ℝ := 1+z 0*z 1

private def omega (z : Fin 6 → ℝ) : ℝ := 1+z 5

private def top (z : Fin 6 → ℝ) : ℝ := delta z+z 2

private def bottom (z : Fin 6 → ℝ) : ℝ := z 1*z 2*omega z

private def factors : Fin 8 → Expr 6 :=
  let δ := Expr.add (constant 1) (.mul (coordinate 0) (coordinate 1))
  ![coordinate 0,coordinate 1,coordinate 2,coordinate 3,coordinate 4,
    .add (constant 1) (coordinate 5),δ,.add δ (coordinate 2)]

def original : Chart 6 6 8 := ⟨factors,
  ![![1,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,1],
    ![0,0,0,1,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,1]],
  ![![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0],![0,1,0,0,0,0,1,0],
    ![0,0,0,0,0,0,1,0],![0,0,0,0,0,0,1,0],![0,1,1,0,0,1,0,0]]⟩

def enlarged : Chart 6 6 8 := ⟨factors,
  ![![1,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,1],
    ![0,0,0,1,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,0,0,0,0,1,1]],
  ![![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,1,1,0,0,1,0,0]]⟩

private noncomputable def originals (z : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![z 0,z 1/delta z,top z/(z 1*delta z),z 3/delta z,z 4/delta z,top z/bottom z]

private noncomputable def enlargeds (z : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![z 0,z 1,top z/z 1,z 3,z 4,delta z*top z/bottom z]

local macro "simplify_factors" : tactic =>
  `(tactic| simp [LaurentSection.scalarProduct,original,enlarged,factors,
    Expr.value,constant_value,coordinate_value,Fin.prod_univ_succ,mul_assoc,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.cons_val_four])

private theorem original_nums (z : Fin 6 → ℝ) (i : Fin 6) :
    scalarProduct original z (original.numerator i) = (![z 0,z 1,top z,z 3,z 4,top z] : Fin 6 → ℝ) i := by
  fin_cases i <;> dsimp [top,delta,omega] <;> simplify_factors

private theorem original_dens (z : Fin 6 → ℝ) (i : Fin 6) :
    scalarProduct original z (original.denominator i) = (![1,delta z,z 1*delta z,delta z,delta z,bottom z] : Fin 6 → ℝ) i := by
  fin_cases i <;> dsimp [bottom,delta,omega] <;> simplify_factors

private theorem enlarged_nums (z : Fin 6 → ℝ) (i : Fin 6) :
    scalarProduct enlarged z (enlarged.numerator i) = (![z 0,z 1,top z,z 3,z 4,delta z*top z] : Fin 6 → ℝ) i := by
  fin_cases i <;> dsimp [top,delta,omega] <;> simplify_factors

private theorem enlarged_dens (z : Fin 6 → ℝ) (i : Fin 6) :
    scalarProduct enlarged z (enlarged.denominator i) = (![1,1,z 1,1,1,bottom z] : Fin 6 → ℝ) i := by
  fin_cases i <;> dsimp [bottom,delta,omega] <;> simplify_factors

private theorem original_rep (z : Fin 6 → ℝ) (hd : 0 < delta z) (ht : 0 < z 1) (hb : 0 < bottom z) :
    Represents original (originals z) z := by
  have htd := mul_pos ht hd
  refine ⟨?_,?_⟩
  · intro i
    rw [original_dens]
    fin_cases i <;> first | exact zero_lt_one | exact hd | exact htd | exact hb
  · intro i
    rw [original_dens,original_nums]
    fin_cases i <;> first | exact mul_one _ | exact div_mul_cancel₀ _ hd.ne' |
      exact div_mul_cancel₀ _ htd.ne' | exact div_mul_cancel₀ _ hb.ne'

private theorem enlarged_rep (z : Fin 6 → ℝ) (ht : 0 < z 1) (hb : 0 < bottom z) :
    Represents enlarged (enlargeds z) z := by
  refine ⟨?_,?_⟩
  · intro i
    rw [enlarged_dens]
    fin_cases i <;> first | exact zero_lt_one | exact ht | exact hb
  · intro i
    rw [enlarged_dens,enlarged_nums]
    fin_cases i <;> first | exact mul_one _ | exact div_mul_cancel₀ _ ht.ne' | exact div_mul_cancel₀ _ hb.ne'

def retained : Fin 5 ↪ Fin 6 := ⟨![0,1,2,3,4], by decide +kernel⟩

def axes := SixSectionData.axes 41

abbrev Budget (U : Unitary4) (x : Fin 6 → ℝ) : Prop :=
  (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional

structure Parameters (x p z : Fin 6 → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ z i
  firstPos : 0 < z 1
  excessPos : 0 < z 2
  projectedDeltaPos : 0 < 1+p 0*p 1
  original_rep : Represents original x z
  enlarged_rep : Represents enlarged p z
  dff : FiveDFFCosts.Signs (p ∘ retained)
  cff : 0 < crossed (p 2) (p 3) (p 5)
  cffSpec : 0 < spectralDff (p 2) (p 3) (p 5)
  cffShiftA : 0 < crossed (p 2) (p 3) (p 5+p 0)
  cffShiftASpec : 0 < spectralDff (p 2) (p 3) (p 5+p 0)
  cffShiftB : 0 < crossed (p 2) (p 5) (p 3+p 1/(1+p 0*p 1))

private def dcfMap : Fin 3 ↪ Fin 6 := ⟨![1,2,5], by decide +kernel⟩
private def cffMap : Fin 3 ↪ Fin 6 := ⟨![2,3,5], by decide +kernel⟩
private def firstShift : Fin 4 ↪ Fin 6 := ⟨![0,2,3,5], by decide +kernel⟩
private def secondShift : Fin 4 ↪ Fin 6 := ⟨![1,2,5,3], by decide +kernel⟩

/-- The coordinates after paying the second principal coefficient. -/
noncomputable def enlargedPoint (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let u := 1-x 0*x 1
  ![x 0,x 1/u,x 2/u,x 3/u,x 4/u,x 5/u]

structure HighChart (x p z : Fin 6 → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ z i
  firstPos : 0 < z 1
  excessPos : 0 < z 2
  projectedDeltaPos : 0 < 1+p 0*p 1
  second_eq : p 1/(1+p 0*p 1) = x 1
  original_rep : Represents original x z
  enlarged_rep : Represents enlarged p z

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
/-- The scalar shared-singleton cap yields a positive chart on either physical support. -/
theorem exists_high_chart (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (hu : 0 < 1-x 0*x 1)
    (hH : 0 < x 5) (hcap : 1-x 0*x 1 < x 1*x 2)
    (hJ : 0 ≤ joint (x 1) (x 2/(1-x 0*x 1)) (x 5/(1-x 0*x 1))) :
    ∃ z, HighChart x (enlargedPoint x) z := by
  let u := 1-x 0*x 1
  let A := x 0
  let B := x 1
  let C := x 2/u
  let F := x 3/u
  let G := x 4/u
  let H := x 5/u
  let T := B/u
  let D := 1+A*T
  let L := T*C-D
  let p := enlargedPoint x
  have hu' : 0 < u := hu
  have hAA : 0 ≤ A := hx 0
  have hBB : 0 ≤ B := hx 1
  have hC : 0 ≤ C := div_nonneg (hx 2) hu'.le
  have hF : 0 ≤ F := div_nonneg (hx 3) hu'.le
  have hG : 0 ≤ G := div_nonneg (hx 4) hu'.le
  have hH' : 0 < H := div_pos hH hu'
  have hD : 0 < D := by dsimp [D,T]; positivity
  have hdu : u*D=1 := by dsimp only [D,T,A,B]; field_simp [hu'.ne']; dsimp [u]; ring
  have hL : 0 < L := by
    apply (mul_pos_iff_of_pos_left (sq_pos_of_pos hu')).mp
    have h : u^2*L = B*x 2-u := by
      calc
        _ = (u*T)*(u*C)-u*(u*D) := by dsimp only [L]; ring
        _ = _ := by
          rw [hdu]
          dsimp only [T,C]
          field_simp [hu'.ne']
    rw [h]
    exact sub_pos.mpr hcap
  have hT : 0 < T := by
    by_contra! ht
    nlinarith only [hL,hD,mul_nonpos_of_nonpos_of_nonneg ht hC]
  change 0 ≤ joint B C H at hJ
  have hbTd : D*B=T := by
    dsimp only [T] at hdu ⊢
    apply (mul_left_cancel₀ hu'.ne')
    rw [← mul_assoc,hdu,one_mul]
    field_simp [hu'.ne']
  have hBc : L*H ≤ D*C := by
    unfold joint at hJ
    nlinarith only [mul_nonneg hD.le hJ,congrArg (fun t => t*C*H) hbTd]
  let R := D*C/(L*H)-1
  have hR : 0 ≤ R := sub_nonneg.mpr ((le_div_iff₀ (mul_pos hL hH')).2 (by simpa using hBc))
  let z : Fin 6 → ℝ := ![A,T,L,F,G,R]
  have hδ : delta z=D := rfl
  have hω : omega z = D*C/(L*H) := by change 1+R=_; dsimp only [R]; ring
  have htC : top z=T*C := by change D+L=T*C; dsimp only [L]; ring
  have hbz : bottom z=T*L*omega z := rfl
  have hb' : 0 < bottom z := by rw [hbz]; exact mul_pos (mul_pos hT hL) (by change 0 < 1+R; positivity)
  have hbH : bottom z*H=T*D*C := by rw [hbz,hω]; field_simp [(mul_pos hL hH').ne',hL.ne',hH'.ne']
  have he : enlargeds z=p := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · change top z/T = C
      rw [htC, mul_comm, mul_div_cancel_right₀ _ hT.ne']
    · rfl
    · rfl
    · change delta z*top z/bottom z = H
      apply (div_eq_iff hb'.ne').2
      rw [hδ,htC]
      nlinarith only [hbH]
  have ho : originals z=x := by
    ext i
    fin_cases i
    · rfl
    · change T/D=B
      exact (div_eq_iff hD.ne').2 (by simpa only [mul_comm] using hbTd.symm)
    · change top z/(T*D)=x 2
      apply (div_eq_iff (mul_pos hT hD).ne').2
      rw [htC]
      dsimp only [C]
      apply mul_left_cancel₀ hu'.ne'
      rw [show u*(T*(x 2/u))=T*x 2 by field_simp [hu'.ne']]
      nlinarith only [congrArg (fun p => T*x 2*p) hdu]
    · change F/D=x 3
      dsimp only [F]
      rw [div_div, hdu, div_one]
    · change G/D=x 4
      dsimp only [G]
      rw [div_div, hdu, div_one]
    · change top z/bottom z=x 5
      apply (div_eq_iff hb'.ne').2
      have heq : x 5=u*H := by dsimp only [H]; field_simp [hu'.ne']
      rw [htC,heq]
      nlinarith only [congrArg (u*·) hbH,congrArg (fun p => T*C*p) hdu]
  have hratio : p 1/(1+p 0*p 1)=x 1 := by
    change T/D=B
    exact (div_eq_iff hD.ne').2 (by simpa only [mul_comm] using hbTd.symm)
  have hp : Represents enlarged (enlargedPoint x) z := by
    change Represents enlarged p z
    rw [← he]
    exact enlarged_rep z hT hb'
  refine ⟨z,⟨?_,hT,hL,hD,hratio,ho ▸ original_rep z hD hT hb',hp⟩⟩
  intro i
  fin_cases i <;> first | exact hAA | exact hT.le | exact hL.le | exact hF | exact hG | exact hR

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
/-- The two true projections and the positive chart cover the entire high region with a nonzero last coordinate. -/
theorem exists_parameters (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : Budget U x)
    (hH : 0 < x 5) (hcap : 1-x 0*x 1 < x 1*x 2) : ∃ p z, Parameters x p z := by
  obtain ⟨hu,hyA,hcA⟩ := SixChamberProjection.projected_budget U axes 0 1 (by decide) (by decide +kernel) x hx hc
  obtain ⟨_,hyB,hcB⟩ := SixChamberProjection.projected_budget U axes 1 0 (by decide) (by decide +kernel) x hx hc
  rw [mul_comm (x 1) (x 0)] at hyB hcB
  let yA := SixChamberProjection.projected axes 1 x (1-x 0*x 1)
  let yB := SixChamberProjection.projected axes 0 x (1-x 0*x 1)
  let p := enlargedPoint x
  have hJ := FiveChamberGenerators.dcf_nonneg U axes 2 dcfMap (by decide +kernel) yB hyB hcB
  rw [FiveChamberGenerators.dcf_value] at hJ
  obtain ⟨z,hz⟩ := exists_high_chart x hx hu hH hcap hJ
  have hCFF := SixCrossedCosts.cff_pos U false axes 0 cffMap (by decide +kernel) yA hyA hcA
  have hCFFS := SixCrossedCosts.cff_pos U true axes 0 cffMap (by decide +kernel) yA hyA hcA
  have hA' := SixCrossedCosts.shifted_pos U false axes 0 firstShift (by decide +kernel) yA hyA hcA
  have hAS := SixCrossedCosts.shifted_pos U true axes 0 firstShift (by decide +kernel) yA hyA hcA
  have hB' := SixCrossedCosts.shifted_pos U false axes 2 secondShift (by decide +kernel) yB hyB hcB
  have hDFF := SectionEmbedding.restrict_budget U 0 FiveDFFCosts.axes axes retained (by decide +kernel) yA hyA hcA
  have hDFF' := FiveDFFCosts.signs (BudgetSymmetry.stabilizerUnitary 0 U) (yA ∘ retained) (fun i => hyA _) hDFF
  have hB'D : 0 < crossed (p 2) (p 5) (p 3+p 1/(1+p 0*p 1)) := by
    rw [hz.second_eq]
    exact hB'
  refine ⟨p,z,⟨hz.nonneg,hz.firstPos,hz.excessPos,hz.projectedDeltaPos,hz.original_rep,hz.enlarged_rep,?_,
    hCFF,hCFFS,hA',hAS,hB'D⟩⟩
  exact ⟨hDFF'.joint_nonneg,hDFF'.crossed_pos,hDFF'.spectral_pos,hDFF'.shifted_pos,hDFF'.shifted_spectral_pos⟩

theorem scale_pos_of_coordinates (z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i) (ht : 0 < z 1) (hl : 0 < z 2)
    (t l w d : ℕ) :
    0 < scalarProduct original z ![0,t,l,0,0,w,d,0] := by
  have hw : 0 < 1+z 5 := add_pos_of_pos_of_nonneg zero_lt_one (hz 5)
  have hd : 0 < 1+z 0*z 1 := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hz 0) ht.le)
  have hs : scalarProduct original z ![0,t,l,0,0,w,d,0] = z 1^t*(z 2^l*((1+z 5)^w*(1+z 0*z 1)^d)) := by
    simplify_factors
  rw [hs]
  exact mul_pos (pow_pos ht _) (mul_pos (pow_pos hl _) (mul_pos (pow_pos hw _) (pow_pos hd _)))

theorem scale_pos {x p z : Fin 6 → ℝ} (h : Parameters x p z) (t l w d : ℕ) :
    0 < scalarProduct original z ![0,t,l,0,0,w,d,0] :=
  scale_pos_of_coordinates z h.nonneg h.firstPos h.excessPos t l w d

end OMA.MDO4.DoubleDCFHighParameters
