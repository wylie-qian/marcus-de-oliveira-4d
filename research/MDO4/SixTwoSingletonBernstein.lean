import MDO4.SixTwoSingletonGenerators
import MDO4.SixChamberProjection
import MDO4.SixSectionData

/-! Strict positivity of the two-principal, two-singleton six-axis section. -/

namespace OMA.MDO4.SixTwoSingletonBernstein

open scoped BigOperators
open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost expectation exceptional)
open BudgetSymmetry (ordinaryCost_stabilizer exceptional_stabilizer)
open SectionPolynomial (Term value value_nonneg)
open SectionExpression (Expr)
open SectionEmbedding (liftTable restrict_budget value_lift)
open SectionFactorBudget (PositiveOnBudget)
open FiveChamberCertificate (constant coordinate sub)
open FiveChamberCoordinates (power power_value)
open FiveChamberGenerators (lift_pos)
open SixSectionData (axes terms)
open SixChamberProjection (projected projected_budget)
open SixTwoSingletonData (row certificate certificateDegree stripped boundary divisor17)
open SixTwoSingletonGenerators (normalizedAxes generator generator_nonneg)

private def surviving : Fin 5 ↪ Fin 6 := ⟨![0,2,3,4,5], by decide +kernel⟩
private def boundaryMap : Fin 5 ↪ Fin 6 := ⟨![1,2,3,4,5], by decide +kernel⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem middle_checked (j : Fin 6) :
    FiveChamberCertificate.check (certificateDegree j) generator (fun _ => false) (certificate j) = true := by
  fin_cases j <;> decide +kernel

private theorem middle_pos (j : Fin 6) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h : ∀ i, 0 ≤ (generator i).value x) : 0 < value x (row ⟨j.val+1,by omega⟩) := by
  have hj : (certificate j).factor = row ⟨j.val+1, by omega⟩ := by fin_cases j <;> rfl
  rw [← hj]
  exact FiveChamberCertificate.factor_pos _ _ _ _ (middle_checked j) x hx h (by simp)

private def top : Expr 5 :=
  .mul (coordinate 0) (.mul (.add (constant 1) (coordinate 1))
    (.mul (.add (constant 1) (coordinate 2)) (.table divisor17)))

set_option maxRecDepth 24000 in
private theorem top_pos (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i) (ha : 0 < x 0)
    (hc : (∑ i, x i*ordinaryCost (weight U) (normalizedAxes i)) < -expectation (weight U) exceptional) :
    0 < value x (row 7) := by
  have hp := SixTwoSingletonGenerators.face17 U x hx hc
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] at hp
  change 0 < (Expr.table (row 7)).value x
  rw [SectionExpression.value_eq_of_check 3 (.table (row 7)) top (by decide +kernel) x]
  simp only [top, Expr.value, FiveChamberCertificate.coordinate_value,
    FiveChamberCertificate.constant_value, Int.cast_one]
  exact mul_pos ha (mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (hx 1))
    (mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (hx 2)) hp))

private theorem rows_nonneg (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h : ∀ i, 0 ≤ (generator i).value x) (ht : 0 < value x (row 7)) (j : Fin 8) :
    0 ≤ value x (row j) := by
  fin_cases j
  · apply value_nonneg x hx
    change ∀ t ∈ row 0, 0 ≤ t.coefficient
    have hn : (row 0).all (fun t => decide (0 ≤ t.coefficient)) = true := by decide +kernel
    simpa only [List.all_eq_true,decide_eq_true_eq] using hn
  · exact (middle_pos 0 x hx h).le
  · exact (middle_pos 1 x hx h).le
  · exact (middle_pos 2 x hx h).le
  · exact (middle_pos 3 x hx h).le
  · exact (middle_pos 4 x hx h).le
  · exact (middle_pos 5 x hx h).le
  · exact ht.le

private def oneMinus : Expr 6 := sub (constant 1) (coordinate 1)

private def freeDegree (t : Term 6) : ℕ := t.powers 2+t.powers 3+t.powers 4+t.powers 5

private def numeratorTerm (t : Term 6) : Expr 6 :=
  .mul (.table [⟨t.coefficient,
    ![1+t.powers 0-t.powers 1,freeDegree t,t.powers 2,t.powers 3,t.powers 4,t.powers 5]⟩])
    (power oneMinus (t.powers 1))

private def numerator : List (Term 6) → Expr 6
  | [] => constant 0
  | t :: ts => .add (numeratorTerm t) (numerator ts)

private def piece (j : Fin 8) : Expr 6 :=
  .mul (.mul (power (coordinate 1) j.val) (power oneMinus (7-j.val)))
    (.table (liftTable surviving (row j)))

private def sumPieces : List (Fin 8) → Expr 6
  | [] => constant 0
  | j :: js => .add (piece j) (sumPieces js)

private def bernstein : Expr 6 :=
  .mul (coordinate 1) (.add (piece 7) (sumPieces [0,1,2,3,4,5,6]))

private theorem literal_six {T : Type*} (a b c d f g : T) :
    let v : Fin 6 → T := ![a,b,c,d,f,g]
    v 0 = a ∧ v 1 = b ∧ v 2 = c ∧ v 3 = d ∧ v 4 = f ∧ v 5 = g :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem prod_six {T : Type*} [CommMonoid T] (f : Fin 6 → T) :
    (∏ i, f i) = f 0*(f 1*f 2*f 3*f 4*f 5) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_five]
  rfl

private noncomputable def augmented (x : Fin 6 → ℝ) (u : ℝ) : Fin 6 → ℝ :=
  ![x 0,u,x 2/u,x 3/u,x 4/u,x 5/u]

private theorem numeratorTerm_value (x : Fin 6 → ℝ) (u : ℝ) (hu : 0 < u)
    (hab : 1-u = x 0*x 1) (t : Term 6) (ht : t.powers 1 ≤ 1+t.powers 0) :
    (numeratorTerm t).value (augmented x u) = x 0*value x [t] := by
  have ha : x 0^(1+t.powers 0-t.powers 1)*(1-u)^t.powers 1 =
      x 0*x 0^t.powers 0*x 1^t.powers 1 := by
    rw [hab,mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel ht,pow_add,pow_one]
  have hscale (z : ℝ) : u*(z/u) = z := by field_simp [hu.ne']
  have htail : u^freeDegree t*((x 2/u)^t.powers 2*(x 3/u)^t.powers 3*
      (x 4/u)^t.powers 4*(x 5/u)^t.powers 5) =
      x 2^t.powers 2*x 3^t.powers 3*x 4^t.powers 4*x 5^t.powers 5 := by
    calc
      _ = (u*(x 2/u))^t.powers 2*(u*(x 3/u))^t.powers 3*
          (u*(x 4/u))^t.powers 4*(u*(x 5/u))^t.powers 5 := by
        simp only [freeDegree,pow_add,mul_pow]
        ring
      _ = _ := by simp only [hscale]
  simp only [numeratorTerm,Expr.value,oneMinus,power_value,FiveChamberCertificate.sub_value,
    FiveChamberCertificate.coordinate_value,FiveChamberCertificate.constant_value,Int.cast_one,
    value,add_zero,prod_six,augmented,literal_six]
  calc
    _ = (t.coefficient : ℝ)*
        (x 0^(1+t.powers 0-t.powers 1)*(1-u)^t.powers 1)*
        (u^freeDegree t*((x 2/u)^t.powers 2*(x 3/u)^t.powers 3*(x 4/u)^t.powers 4*(x 5/u)^t.powers 5)) := by ring
    _ = _ := by rw [ha,htail]; ring

private theorem numerator_value (x : Fin 6 → ℝ) (u : ℝ) (hu : 0 < u) (hab : 1-u = x 0*x 1)
    (l : List (Term 6)) (hl : ∀ t ∈ l, t.powers 1 ≤ 1+t.powers 0) :
    (numerator l).value (augmented x u) = x 0*value x l := by
  induction l with
  | nil => simp [numerator,value]
  | cons t l ih =>
    have ht := numeratorTerm_value x u hu hab t (hl t List.mem_cons_self)
    simp only [value,add_zero] at ht
    rw [numerator,Expr.value,ht,ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)),value,mul_add]

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
private theorem cleared_identity (z : Fin 6 → ℝ) : (numerator stripped).value z = bernstein.value z :=
  SectionExpression.value_eq_of_check 8 _ _ (by decide +kernel) z

private theorem piece_value (j : Fin 8) (z : Fin 6 → ℝ) :
    (piece j).value z = (z 1^j.val*(1-z 1)^(7-j.val))*value (z ∘ surviving) (row j) := by
  simp only [piece,Expr.value,power_value,FiveChamberCertificate.coordinate_value,oneMinus,
    FiveChamberCertificate.sub_value,FiveChamberCertificate.constant_value,Int.cast_one,
    value_lift surviving surviving.injective]

private theorem sumPieces_nonneg (z : Fin 6 → ℝ) (hu : 0 ≤ z 1) (hv : 0 ≤ 1-z 1)
    (hrows : ∀ j, 0 ≤ value (z ∘ surviving) (row j)) (js : List (Fin 8)) :
    0 ≤ (sumPieces js).value z := by
  induction js with
  | nil => simp [sumPieces]
  | cons j js ih =>
    rw [sumPieces,Expr.value,piece_value]
    exact add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hu _) (pow_nonneg hv _)) (hrows j)) ih

private theorem projected_augmented (x : Fin 6 → ℝ) (u : ℝ) (i : Fin 5) :
    projected (axes 21) 1 x u (surviving i) = augmented x u (surviving i) := by
  fin_cases i <;> rfl

private theorem normalized_budget (U : Unitary4) (x : Fin 6 → ℝ) (u : ℝ)
    (hx : ∀ i, 0 ≤ projected (axes 21) 1 x u i)
    (hc : (∑ i, projected (axes 21) 1 x u i*ordinaryCost (weight U) (axes 21 i)) <
      -expectation (weight U) exceptional) :
    let y := augmented x u ∘ surviving
    (∀ i, 0 ≤ y i) ∧ (∑ i, y i*ordinaryCost (weight U) (normalizedAxes i)) <
      -expectation (weight U) exceptional := by
  have hmap : ∀ i, ContactOrbitData.axis 0 (normalizedAxes i) = axes 21 (surviving i) :=
    by decide +kernel
  have hzero : ∀ i : Fin 13, ContactOrbitData.axis 0 i = i := by decide +kernel
  have h := restrict_budget U 0 normalizedAxes (axes 21) surviving hmap
    (projected (axes 21) 1 x u) hx hc
  simp only [ordinaryCost_stabilizer, exceptional_stabilizer, hzero,
    Function.comp_apply, projected_augmented] at h
  refine ⟨fun i => ?_, h⟩
  change 0 ≤ augmented x u (surviving i)
  rw [← projected_augmented]
  exact hx (surviving i)

set_option maxRecDepth 24000 in
private theorem stripped_pos (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) (axes 21 i)) < -expectation (weight U) exceptional)
    (ha : 0 < x 0) : 0 < value x stripped := by
  let u := 1-x 0*x 1
  let z := augmented x u
  let y := z ∘ surviving
  obtain ⟨hu,hpx,hpc⟩ := projected_budget U (axes 21) 0 1 (by decide) (by decide +kernel) x hx hc
  have hu' : 0 < u := hu
  obtain ⟨hy,hyc⟩ := normalized_budget U x u hpx hpc
  have hav : 0 < y 0 := ha
  have ht := top_pos U y hy hav hyc
  have hrows := rows_nonneg y hy (generator_nonneg U y hy hyc) ht
  have hneg : 0 ≤ 1-z 1 := by
    change 0 ≤ 1-(1-x 0*x 1)
    linarith only [mul_nonneg (hx 0) (hx 1)]
  have huz : 0 < z 1 := hu'
  have hp7 : 0 < (piece 7).value z := by
    rw [piece_value]
    simp only [show (7:Fin 8).val=7 from rfl, Nat.sub_self, pow_zero, mul_one]
    exact mul_pos (pow_pos huz _) ht
  have hb : 0 < bernstein.value z := by
    simp only [bernstein,Expr.value,FiveChamberCertificate.coordinate_value]
    exact mul_pos huz (add_pos_of_pos_of_nonneg hp7 (sumPieces_nonneg z huz.le hneg hrows _))
  have ht' : ∀ t ∈ stripped, t.powers 1 ≤ 1+t.powers 0 := by
    have ht' : stripped.all (fun t => decide (t.powers 1 ≤ 1+t.powers 0)) = true := by decide +kernel
    simpa only [List.all_eq_true,decide_eq_true_eq] using ht'
  rw [← cleared_identity, numerator_value x u hu' (by dsimp [u]; ring) stripped ht'] at hb
  exact (mul_pos_iff_of_pos_left ha).1 hb

private theorem value_filter_zero {s : ℕ} (x : Fin s → ℝ) (i : Fin s) (hi : x i = 0)
    (l : List (Term s)) : value x l = value x (l.filter (fun t => decide (t.powers i = 0))) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    by_cases ht : t.powers i = 0
    · simp [ht,value,ih]
    · have hz : (∏ j, x j ^ t.powers j) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [hi, zero_pow ht]
      simp [ht,value,hz,ih]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem boundary_pos (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) (axes 21 i)) < -expectation (weight U) exceptional)
    (ha : x 0 = 0) : 0 < value x (terms 21) := by
  have hp := lift_pos U 2 (FiveSectionData.axes 46) (axes 21) boundaryMap boundaryMap.injective
    (by decide +kernel) _ (FiveCompleteSigns.evaluate_pos 46) x hx hc
  rw [value_filter_zero x 0 ha]
  change 0 < (Expr.table ((terms 21).filter (fun t => decide (t.powers 0 = 0)))).value x
  rw [SectionExpression.value_eq_of_check 3 _ (.table boundary) (by decide +kernel) x,
    SectionExpression.value_eq_of_check 3 (.table boundary)
      (.table (liftTable boundaryMap (FiveSectionData.terms 46))) (by decide +kernel) x]
  exact hp

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
/-- The normalized factor of section 21 is positive on the strict genuine unitary budget. -/
theorem evaluate_pos : PositiveOnBudget (axes 21) (terms 21) := by
  intro U x hx hc
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  rcases (hx 0).eq_or_lt with hz | hp
  · exact boundary_pos U x hx hc hz.symm
  · let p := Expr.mul (.add (constant 1) (coordinate 5)) (.table stripped)
    change 0 < (Expr.table (terms 21)).value x
    rw [SectionExpression.value_eq_of_check 3 _ p (by decide +kernel) x]
    simp only [p,Expr.value,FiveChamberCertificate.coordinate_value,
      FiveChamberCertificate.constant_value,Int.cast_one]
    exact mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (hx 5)) (stripped_pos U x hx hc hp)

end OMA.MDO4.SixTwoSingletonBernstein
