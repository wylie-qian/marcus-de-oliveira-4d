import MDO4.FiveSectionProjection

/-! The second five-axis principal compression, checked in the Bernstein basis. -/

namespace OMA.MDO4.FivePrincipalBernstein

open scoped BigOperators Matrix
open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open SectionPolynomial (Term value value_nonneg polynomial)
open FiveSectionData (axes terms)

variable {R : Type*} [CommRing R]

private def delta (a d f : R) : R := (1+d)*(1+f)+a*(1-d*f)

private def joint (a c d : R) : R := c+d-a*c*d

private def psi (a d f : R) : R :=
  (a^2+a+1)*(d+f)+1+a+(1+a-2*a^2)*d*f

private def base (a c d f u : R) : R :=
  let W := 1+c+d
  let L₀ := (2-u)*c^2*(1+f)+c*d*(1+f)+(3-u)*c*f+(2+u-u^2)*c+
    (u^2-2*u+2)*d*f+d+f+2*u-u^2
  let L₁ := c*(1+f)*(1-d)+u*d*f+(2-u)*(d+f)+u
  let L₂ := c*(d^2*f-d*f+d+f)+(1+d)*(d+f-2*d*f)
  W*L₀+a*(1+c)*W*L₁+a^2*(1+c)*L₂

private def tailWeight (c d f u : R) : R := (c+u)*(1+f)*(1+c+d)^2

private def factor (a b c d f : R) : R :=
  let u := 1-a*b
  (1+f)*(base a c d f u+b*tailWeight c d f u)

-- The integer remainders after subtracting the stated generators from 12 P_j.
private def remainderTerms : Fin 4 → List (Term 4) := ![
  [
    ⟨12, ![0, 0, 0, 0]⟩,
    ⟨12, ![0, 1, 0, 0]⟩,
    ⟨24, ![1, 0, 0, 0]⟩,
    ⟨12, ![1, 0, 0, 1]⟩,
    ⟨12, ![1, 0, 1, 0]⟩,
    ⟨24, ![1, 1, 0, 0]⟩,
    ⟨12, ![2, 0, 0, 0]⟩,
    ⟨24, ![2, 0, 0, 1]⟩,
    ⟨24, ![2, 0, 1, 0]⟩,
    ⟨12, ![2, 1, 0, 0]⟩,
    ⟨12, ![3, 0, 0, 1]⟩,
    ⟨12, ![3, 0, 1, 0]⟩
  ],
  [
    ⟨36, ![0, 0, 0, 0]⟩,
    ⟨12, ![0, 0, 0, 1]⟩,
    ⟨24, ![0, 0, 1, 0]⟩,
    ⟨60, ![0, 1, 0, 0]⟩,
    ⟨12, ![0, 1, 0, 1]⟩,
    ⟨24, ![0, 1, 1, 0]⟩,
    ⟨24, ![0, 2, 0, 0]⟩,
    ⟨78, ![1, 0, 0, 0]⟩,
    ⟨42, ![1, 0, 0, 1]⟩,
    ⟨66, ![1, 0, 1, 0]⟩,
    ⟨30, ![1, 0, 1, 1]⟩,
    ⟨12, ![1, 0, 2, 0]⟩,
    ⟨132, ![1, 1, 0, 0]⟩,
    ⟨48, ![1, 1, 0, 1]⟩,
    ⟨48, ![1, 1, 1, 0]⟩,
    ⟨48, ![1, 2, 0, 0]⟩,
    ⟨42, ![2, 0, 0, 0]⟩,
    ⟨78, ![2, 0, 0, 1]⟩,
    ⟨90, ![2, 0, 1, 0]⟩,
    ⟨18, ![2, 0, 1, 1]⟩,
    ⟨24, ![2, 0, 2, 0]⟩,
    ⟨72, ![2, 1, 0, 0]⟩,
    ⟨60, ![2, 1, 0, 1]⟩,
    ⟨48, ![2, 1, 1, 0]⟩,
    ⟨24, ![2, 2, 0, 0]⟩,
    ⟨42, ![3, 0, 0, 1]⟩,
    ⟨42, ![3, 0, 1, 0]⟩,
    ⟨12, ![3, 0, 2, 0]⟩,
    ⟨24, ![3, 1, 0, 1]⟩,
    ⟨24, ![3, 1, 1, 0]⟩
  ],
  [
    ⟨36, ![0, 0, 0, 0]⟩,
    ⟨24, ![0, 0, 0, 1]⟩,
    ⟨48, ![0, 0, 1, 0]⟩,
    ⟨24, ![0, 0, 1, 1]⟩,
    ⟨12, ![0, 0, 2, 0]⟩,
    ⟨84, ![0, 1, 0, 0]⟩,
    ⟨48, ![0, 1, 0, 1]⟩,
    ⟨72, ![0, 1, 1, 0]⟩,
    ⟨24, ![0, 1, 1, 1]⟩,
    ⟨12, ![0, 1, 2, 0]⟩,
    ⟨60, ![0, 2, 0, 0]⟩,
    ⟨24, ![0, 2, 0, 1]⟩,
    ⟨24, ![0, 2, 1, 0]⟩,
    ⟨12, ![0, 3, 0, 0]⟩,
    ⟨84, ![1, 0, 0, 0]⟩,
    ⟨48, ![1, 0, 0, 1]⟩,
    ⟨84, ![1, 0, 1, 0]⟩,
    ⟨36, ![1, 0, 1, 1]⟩,
    ⟨12, ![1, 0, 2, 0]⟩,
    ⟨216, ![1, 1, 0, 0]⟩,
    ⟨120, ![1, 1, 0, 1]⟩,
    ⟨144, ![1, 1, 1, 0]⟩,
    ⟨60, ![1, 1, 1, 1]⟩,
    ⟨12, ![1, 1, 2, 0]⟩,
    ⟨144, ![1, 2, 0, 0]⟩,
    ⟨60, ![1, 2, 0, 1]⟩,
    ⟨36, ![1, 2, 1, 0]⟩,
    ⟨24, ![1, 3, 0, 0]⟩,
    ⟨48, ![2, 0, 0, 0]⟩,
    ⟨84, ![2, 0, 0, 1]⟩,
    ⟨96, ![2, 0, 1, 0]⟩,
    ⟨36, ![2, 0, 1, 1]⟩,
    ⟨48, ![2, 0, 2, 0]⟩,
    ⟨132, ![2, 1, 0, 0]⟩,
    ⟨144, ![2, 1, 0, 1]⟩,
    ⟨120, ![2, 1, 1, 0]⟩,
    ⟨12, ![2, 1, 1, 1]⟩,
    ⟨12, ![2, 1, 2, 0]⟩,
    ⟨84, ![2, 2, 0, 0]⟩,
    ⟨48, ![2, 2, 0, 1]⟩,
    ⟨12, ![2, 2, 1, 0]⟩,
    ⟨12, ![2, 3, 0, 0]⟩,
    ⟨48, ![3, 0, 0, 1]⟩,
    ⟨48, ![3, 0, 1, 0]⟩,
    ⟨24, ![3, 0, 2, 0]⟩,
    ⟨60, ![3, 1, 0, 1]⟩,
    ⟨60, ![3, 1, 1, 0]⟩,
    ⟨12, ![3, 1, 2, 0]⟩,
    ⟨12, ![3, 2, 0, 1]⟩,
    ⟨12, ![3, 2, 1, 0]⟩
  ],
  [
    ⟨12, ![0, 0, 0, 0]⟩,
    ⟨12, ![0, 0, 0, 1]⟩,
    ⟨16, ![0, 0, 1, 0]⟩,
    ⟨16, ![0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 0]⟩,
    ⟨36, ![0, 1, 0, 0]⟩,
    ⟨36, ![0, 1, 0, 1]⟩,
    ⟨33, ![0, 1, 1, 0]⟩,
    ⟨36, ![0, 1, 1, 1]⟩,
    ⟨28, ![0, 2, 0, 0]⟩,
    ⟨28, ![0, 2, 0, 1]⟩,
    ⟨16, ![0, 2, 1, 0]⟩,
    ⟨16, ![0, 2, 1, 1]⟩,
    ⟨12, ![0, 3, 0, 0]⟩,
    ⟨12, ![0, 3, 0, 1]⟩,
    ⟨30, ![1, 0, 0, 0]⟩,
    ⟨18, ![1, 0, 0, 1]⟩,
    ⟨34, ![1, 0, 1, 0]⟩,
    ⟨10, ![1, 0, 1, 1]⟩,
    ⟨1, ![1, 0, 2, 0]⟩,
    ⟨129, ![1, 1, 0, 0]⟩,
    ⟨93, ![1, 1, 0, 1]⟩,
    ⟨108, ![1, 1, 1, 0]⟩,
    ⟨66, ![1, 1, 1, 1]⟩,
    ⟨120, ![1, 2, 0, 0]⟩,
    ⟨84, ![1, 2, 0, 1]⟩,
    ⟨24, ![1, 2, 1, 0]⟩,
    ⟨24, ![1, 2, 1, 1]⟩,
    ⟨24, ![1, 3, 0, 0]⟩,
    ⟨24, ![1, 3, 0, 1]⟩,
    ⟨18, ![2, 0, 0, 0]⟩,
    ⟨30, ![2, 0, 0, 1]⟩,
    ⟨42, ![2, 0, 1, 0]⟩,
    ⟨10, ![2, 0, 1, 1]⟩,
    ⟨16, ![2, 0, 2, 0]⟩,
    ⟨93, ![2, 1, 0, 0]⟩,
    ⟨105, ![2, 1, 0, 1]⟩,
    ⟨87, ![2, 1, 1, 0]⟩,
    ⟨14, ![2, 1, 1, 1]⟩,
    ⟨92, ![2, 2, 0, 0]⟩,
    ⟨68, ![2, 2, 0, 1]⟩,
    ⟨24, ![2, 3, 0, 0]⟩,
    ⟨12, ![2, 3, 0, 1]⟩,
    ⟨18, ![3, 0, 0, 1]⟩,
    ⟨18, ![3, 0, 1, 0]⟩,
    ⟨12, ![3, 0, 2, 0]⟩,
    ⟨45, ![3, 1, 0, 1]⟩,
    ⟨45, ![3, 1, 1, 0]⟩,
    ⟨18, ![3, 1, 2, 0]⟩,
    ⟨20, ![3, 2, 0, 1]⟩,
    ⟨20, ![3, 2, 1, 0]⟩
  ]
]

private def bernstein (a c d f u : R) : R :=
  let r (j : Fin 4) := value (![a,c,d,f] : Fin 4 → R) (remainderTerms j)
  let V := 1-u
  let Δ := delta a d f
  let J := joint a c d
  let Ψ := psi a d f
  r 0*V^4 + (r 1+6*a*Ψ)*u*V^3 +
    (r 2+12*a*d*Δ+(24*a+12*a*d+12*a*c)*Ψ)*u^2*V^2 +
    (r 3+3*c*d*Δ+(3*d+3*a*d+12*a*c*d+12*a*c^2+4*a^2*c*f)*J+
      (8*d+9*c*d+8*c^2+30*a+24*a*d+27*a*c+6*a*c*d+4*a*c^2)*Ψ+
      4*d^2*f*(1-a)^2)*u^3*V +
    12*a*base a c d f 1*u^4

private theorem vector_four {T : Type*} (a c d f : T) :
    let x : Fin 4 → T := ![a,c,d,f]
    x 0 = a ∧ x 1 = c ∧ x 2 = d ∧ x 3 = f := ⟨rfl, rfl, rfl, rfl⟩

private theorem powers_four (a b c d : ℕ) :
    let p : Fin 4 → ℕ := Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.elim0 : Fin 0 → ℕ))))
    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d := ⟨rfl, rfl, rfl, rfl⟩

private theorem powers_five (a b c d f : ℕ) :
    let p : Fin 5 → ℕ :=
      Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons f (Fin.elim0 : Fin 0 → ℕ)))))
    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d ∧ p 4 = f :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 24000 in
private theorem bernstein_identity (a c d f u : R) :
    12*(a*base a (u*c) (u*d) (u*f) u+(1-u)*tailWeight (u*c) (u*d) (u*f) u) =
      u*bernstein a c d f u := by
  unfold bernstein
  dsimp only
  conv_rhs =>
    pattern remainderTerms 0
    cbv
  conv_rhs =>
    pattern remainderTerms 1
    cbv
  conv_rhs =>
    pattern remainderTerms 2
    cbv
  conv_rhs =>
    pattern remainderTerms 3
    cbv
  norm_num [base, tailWeight, delta, joint, psi,
    value, Fin.prod_univ_four, vector_four, powers_four]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 24000 in
private theorem value_row18 (x : Fin 5 → R) :
    value x (terms 18) = factor (x 0) (x 1) (x 2) (x 3) (x 4) := by
  conv_lhs =>
    arg 2
    cbv
  norm_num [value, Fin.prod_univ_five, powers_five]
  simp only [factor, base, tailWeight]
  ring

private theorem remainder_checked : ∀ j : Fin 4,
    (remainderTerms j).all (fun t => decide (0 ≤ t.coefficient)) = true := by decide +kernel

private theorem remainder_nonneg (j : Fin 4) (a c d f : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f) :
    0 ≤ value (![a,c,d,f] : Fin 4 → ℝ) (remainderTerms j) := by
  have hx (i : Fin 4) : 0 ≤ (![a,c,d,f] : Fin 4 → ℝ) i := by
    fin_cases i
    · exact ha
    · exact hc
    · exact hd
    · exact hf
  exact value_nonneg _ hx _ (by simpa only [List.all_eq_true, decide_eq_true_eq] using remainder_checked j)

private theorem bernstein_pos {a c d f u : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hu : 0 < u) (hu1 : u ≤ 1) (hΔ : 0 < delta a d f) (hJ : 0 ≤ joint a c d)
    (hΨ : 0 < psi a d f) (hbase : 0 < base a c d f 1) : 0 < bernstein a c d f u := by
  have hR₀ := remainder_nonneg 0 a c d f ha.le hc hd hf
  have hR₁ := remainder_nonneg 1 a c d f ha.le hc hd hf
  have hR₂ := remainder_nonneg 2 a c d f ha.le hc hd hf
  have hR₃ := remainder_nonneg 3 a c d f ha.le hc hd hf
  have hV : 0 ≤ 1-u := sub_nonneg.mpr hu1
  dsimp only [bernstein]
  positivity

private theorem base_face (a c d f : ℝ) :
    base a c d f 1 = (1+c)*FourAxisFactors.signedFactor 9 a c d f := by
  unfold_four_axis_factors
  simp only [base]
  ring

private theorem joint_nonneg (U : Unitary4) {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a*ordinaryCost (weight U) 0+c*ordinaryCost (weight U) 3+d*ordinaryCost (weight U) 9 <
      -expectation (weight U) exceptional) : 0 ≤ joint a c d := by
  rcases hc.eq_or_lt with he | hc'
  · simp [joint, ← he, hd]
  rcases hd.eq_or_lt with he | hd'
  · simp [joint, ← he, hc]
  have h₂ : a*ordinaryCost (weight U) 0+c*ordinaryCost (weight U) 3+d*ordinaryCost (weight U) 9 <
      2*CanonicalMatrixBudget.canonicalObstruction (weight U) := by
    unfold CanonicalMatrixBudget.canonicalObstruction
    linarith only [h]
  have hu := CanonicalMatrixBudget.unitary_dcf_reciprocal U a c d ha hc' hd' h₂
  rw [div_add_div _ _ hc'.ne' hd'.ne', lt_div_iff₀ (mul_pos hc' hd')] at hu
  unfold joint
  nlinarith only [hu]

private theorem delta_pos (U : Unitary4) {a d f : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (h : a*ordinaryCost (weight U) 0+d*ordinaryCost (weight U) 9+f*ordinaryCost (weight U) 10 <
      -expectation (weight U) exceptional) : 0 < delta a d f := by
  unfold delta
  apply SpectralOrbit.crossed_pair_cost_pos (A := Real.sqrt (ordinaryCost (weight U) 0))
    (F := Real.sqrt (ordinaryCost (weight U) 9)) (G := Real.sqrt (ordinaryCost (weight U) 10)) ha hd hf
  · simpa only [Real.sq_sqrt (ordinaryCost_nonneg U 0)] using CanonicalCrossedBudget.unitary_dff U
  · simp only [Real.sq_sqrt (ordinaryCost_nonneg U 0), Real.sq_sqrt (ordinaryCost_nonneg U 9),
      Real.sq_sqrt (ordinaryCost_nonneg U 10)]
    unfold CanonicalMatrixBudget.canonicalObstruction
    linarith only [h]

private theorem psi_pos (U : Unitary4) {a d f : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (h : a*ordinaryCost (weight U) 0+d*ordinaryCost (weight U) 9+f*ordinaryCost (weight U) 10 <
      -expectation (weight U) exceptional) : 0 < psi a d f := by
  have H := ThreeAxisPositivity.mixedFactor_pos U 6 a d f ha hd hf h
  change 0 < (a*a+a+1)*(d+f)+a+1-(2*a*a-a-1)*d*f at H
  unfold psi
  nlinarith only [H]

private theorem axes_row18 : ∀ i : Fin 5, axes 18 i = (![0, 1, 3, 9, 10] : Fin 5 → Fin 13) i := by
  decide +kernel

/-- The second two-principal five-axis row is strictly positive on the
actual strict unitary budget, including zero ordinary coordinates. -/
theorem evaluate_pos (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i * ordinaryCost (weight U) (axes 18 i)) <
      -expectation (weight U) exceptional) :
    0 < SectionBudget.evaluate x (polynomial (terms 18)) := by
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let f := x 4
  let m := ordinaryCost (weight U)
  have ha : 0 ≤ a := hx 0
  have hb : 0 ≤ b := hx 1
  have hc : 0 ≤ c := hx 2
  have hd : 0 ≤ d := hx 3
  have hf : 0 ≤ f := hx 4
  have hm (i : Fin 13) : 0 ≤ m i := ordinaryCost_nonneg U i
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, value_row18]
  change 0 < factor a b c d f
  rcases ha.eq_or_lt with hz | ha'
  · rw [← hz]
    simp only [factor, zero_mul, sub_zero, base, tailWeight]
    ring_nf
    positivity
  let E := c*m 3+d*m 9+f*m 10
  have hE : 0 ≤ E := add_nonneg (add_nonneg (mul_nonneg hc (hm 3)) (mul_nonneg hd (hm 9)))
    (mul_nonneg hf (hm 10))
  have hsum : a*m 0+b*m 1+E < -expectation (weight U) exceptional := by
    simp only [Fin.sum_univ_five, axes_row18] at hcost
    change a*m 0+b*m 1+c*m 3+d*m 9+f*m 10 < -expectation (weight U) exceptional at hcost
    dsimp only [E]
    linarith only [hcost]
  let u := 1-a*b
  obtain ⟨hu, hbudget⟩ := FiveSectionProjection.compress_principal_pair U ha hb hE hsum
  have hu' : 0 < u := hu
  have hu1 : u ≤ 1 := sub_le_self 1 (mul_nonneg ha hb)
  let C := c/u
  let D := d/u
  let F := f/u
  have hC : 0 ≤ C := div_nonneg hc hu.le
  have hD : 0 ≤ D := div_nonneg hd hu.le
  have hF : 0 ≤ F := div_nonneg hf hu.le
  have hval : C*m 3+D*m 9+F*m 10 = E/u := by dsimp only [C,D,F,E]; ring
  have hsum' : a*m 0+C*m 3+D*m 9+F*m 10 < -expectation (weight U) exceptional := by
    change a*m 0+E/u < -expectation (weight U) exceptional at hbudget
    linarith only [hval,hbudget]
  have hDCF : a*m 0+C*m 3+D*m 9 < -expectation (weight U) exceptional := by
    linarith only [hsum', mul_nonneg hF (hm 10)]
  have hDFF : a*m 0+D*m 9+F*m 10 < -expectation (weight U) exceptional := by
    linarith only [hsum', mul_nonneg hC (hm 3)]
  have hbase : 0 < base a C D F 1 := by
    rw [base_face]
    apply mul_pos (by positivity)
    let y : Fin 4 → ℝ := ![a,C,D,F]
    have hy (i : Fin 4) : 0 ≤ y i := by
      fin_cases i
      · exact ha
      · exact hC
      · exact hD
      · exact hF
    apply FourAxisFactors.signedFactor_pos U 9 y hy
    rw [Fin.sum_univ_four]
    exact hsum'
  have hB := bernstein_pos ha' hC hD hF hu' hu1 (delta_pos U ha hD hF hDFF)
    (joint_nonneg U ha hC hD hDCF) (psi_pos U ha hD hF hDFF) hbase
  have hmul (z : ℝ) : u*(z/u) = z := by field_simp [hu'.ne']
  have hidentity := bernstein_identity a C D F u
  rw [show u*C=c from hmul c, show u*D=d from hmul d, show u*F=f from hmul f] at hidentity
  have hroot : 12*a*factor a b c d f = u*(1+f)*bernstein a C D F u := by
    have hr : 1-u=a*b := by dsimp only [u]; ring
    calc
      12*a*factor a b c d f =
          (1+f)*(12*(a*base a c d f u+(1-u)*tailWeight c d f u)) := by
        simp only [factor, hr, u]
        ring
      _ = u*(1+f)*bernstein a C D F u := by rw [hidentity]; ring
  have ht : 0 < 12*a*factor a b c d f := by rw [hroot]; positivity
  exact (mul_pos_iff_of_pos_left (show 0 < 12*a by positivity)).1 ht

end OMA.MDO4.FivePrincipalBernstein
