import MDO4.HarmonicPrincipalBudget

/-! Exact clearing and sign certificates for the two harmonic parameters of a principal budget. -/
namespace OMA.MDO4.HarmonicSection

open scoped BigOperators Matrix
open SectionExpression (Expr)
open SectionPolynomial (Term value)
open FiveChamberCertificate (constant coordinate)
open FiveChamberCoordinates (power)

def first : Fin 3 ↪ Fin 5 := ⟨![0,1,2],by decide +kernel⟩

def slack : Expr 5 := .add (constant 1) (.neg (.mul (coordinate 2) (.add (coordinate 0) (coordinate 1))))

private def denominator : Expr 5 := .mul (coordinate 2) (.add (constant 1) (coordinate 3))
private def numerator : Expr 5 := .mul (.mul slack (coordinate 3)) (.add (constant 1) (coordinate 4))

private def principalTerm (t : Term 5) : Term 5 :=
  ⟨t.coefficient,![t.powers 0,t.powers 1,t.powers 2,0,0]⟩

private def clearedTerm (D C : ℕ) (e : Term 5) : Expr 5 :=
  let k := e.powers 3+e.powers 4
  .mul (.table [principalTerm e]) (.mul (power numerator k)
    (.mul (power denominator (D-k)) (power (coordinate 4) (C-e.powers 4))))

private def cleared (D C : ℕ) : List (Term 5) → Expr 5
  | [] => constant 0
  | e :: es => .add (clearedTerm D C e) (cleared D C es)

private theorem scalar {L N y f r : ℝ} (hn : y*L = N) (hn' : f*L*r = N)
    (p k D C : ℕ) (hd : p+k ≤ D) (hc : k ≤ C) :
    L^D*r^C*(y^p*f^k) = N^(p+k)*L^(D-(p+k))*r^(C-k) := by
  have hL : L^D = L^p*L^k*L^(D-(p+k)) := by rw [← pow_add, ← pow_add, Nat.add_sub_of_le hd]
  have hR : r^C = r^k*r^(C-k) := by rw [← pow_add, Nat.add_sub_of_le hc]
  calc
    _ = (y*L)^p*(f*L*r)^k*L^(D-(p+k))*r^(C-k) := by rw [hL,hR]; simp only [mul_pow]; ring
    _ = _ := by rw [hn,hn',pow_add]

structure Parameters (x z : Fin 5 → ℝ) : Prop where
  principal : ∀ i, x (first i) = z (first i)
  positive : ∀ i, 0 < z i
  slack_pos : 0 < slack.value z
  singleton : x 3 * denominator.value z = numerator.value z
  crossed : x 4 * denominator.value z * z 4 = numerator.value z

theorem exists_parameters (x : Fin 5 → ℝ) (hx : ∀ i, 0 < x i)
    (h : x 2*(x 0+x 1+x 3*x 4/(x 3+x 4)) < 1) : ∃ z, Parameters x z := by
  obtain ⟨t,r,ht,hr,hy,hf⟩ := HarmonicPrincipalBudget.parameters (hx 2) (hx 3) (hx 4) h
  let z : Fin 5 → ℝ := ![x 0,x 1,x 2,t,r]
  have hz₀ : z 0 = x 0 := rfl
  have hz₁ : z 1 = x 1 := rfl
  have hz₂ : z 2 = x 2 := rfl
  have hz₃ : z 3 = t := rfl
  have hz₄ : z 4 = r := rfl
  have hsl : 0 < 1-x 2*(x 0+x 1) := by
    have hp := mul_pos (hx 2) (div_pos (mul_pos (hx 3) (hx 4)) (add_pos (hx 3) (hx 4)))
    linarith only [h,hp]
  refine ⟨z,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i
    · exact hx 0
    · exact hx 1
    · exact hx 2
    · exact ht
    · exact hr
  · simpa only [slack,Expr.value,FiveChamberCertificate.constant_value,
      FiveChamberCertificate.coordinate_value,Int.cast_one,sub_eq_add_neg,hz₀,hz₁,hz₂] using hsl
  · simpa only [denominator,numerator,slack,Expr.value,FiveChamberCertificate.constant_value,
      FiveChamberCertificate.coordinate_value,Int.cast_one,sub_eq_add_neg,hz₀,hz₁,hz₂,hz₃,hz₄] using hy
  · simpa only [denominator,numerator,slack,Expr.value,FiveChamberCertificate.constant_value,
      FiveChamberCertificate.coordinate_value,Int.cast_one,sub_eq_add_neg,hz₀,hz₁,hz₂,hz₃,hz₄] using hf

private theorem cleared_value (D C : ℕ) (p : List (Term 5)) (x z : Fin 5 → ℝ) (hz : Parameters x z)
    (hb : ∀ e ∈ p, e.powers 3+e.powers 4 ≤ D ∧ e.powers 4 ≤ C) :
    (cleared D C p).value z = denominator.value z^D*(z 4)^C*value x p := by
  have h₀ : x 0 = z 0 := hz.principal 0
  have h₁ : x 1 = z 1 := hz.principal 1
  have h₂ : x 2 = z 2 := hz.principal 2
  induction p with
  | nil => simp [cleared,value]
  | cons e l ih =>
    have H := scalar hz.singleton hz.crossed (e.powers 3) (e.powers 4) D C
      (hb _ List.mem_cons_self).1 (hb _ List.mem_cons_self).2
    have hrest : value z [principalTerm e] = (e.coefficient : ℝ)*(z 0^e.powers 0*z 1^e.powers 1*z 2^e.powers 2) := by
      simp [value,principalTerm,Fin.prod_univ_five,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four]
    simp only [cleared,Expr.value,ih (fun u hu => hb u (List.mem_cons_of_mem _ hu)),
      clearedTerm,FiveChamberCoordinates.power_value,FiveChamberCertificate.coordinate_value,hrest]
    simp only [value,Fin.prod_univ_five,h₀,h₁,h₂]
    linear_combination -(e.coefficient : ℝ)*(z 0^e.powers 0*z 1^e.powers 1*z 2^e.powers 2)*H

structure Piece (k : ℕ) where
  monomial : Term 5
  slackPower : ℕ
  index : Fin k

private def contribution {k : ℕ} (g : Fin k → List (Term 3)) (w : Piece k) : Expr 5 :=
  .mul (.table [w.monomial]) (.mul (power slack w.slackPower) (.table (SectionEmbedding.liftTable first (g w.index))))

private def total {k : ℕ} (g : Fin k → List (Term 3)) : List (Piece k) → Expr 5
  | [] => constant 0
  | w :: ws => .add (contribution g w) (total g ws)

private theorem contribution_value {k : ℕ} (g : Fin k → List (Term 3)) (w : Piece k) (z : Fin 5 → ℝ) :
    (contribution g w).value z = ((w.monomial.coefficient : ℝ)*∏ i, z i^w.monomial.powers i)*
      ((slack.value z)^w.slackPower*value (z ∘ first) (g w.index)) := by
  simp [contribution,Expr.value,FiveChamberCoordinates.power_value,SectionEmbedding.value_lift first first.injective,value]

private theorem term_pos {k : ℕ} (w : Piece k) (z : Fin 5 → ℝ) (hz : ∀ i, 0 < z i)
    (hw : 0 < w.monomial.coefficient) : 0 < (w.monomial.coefficient : ℝ)*∏ i, z i^w.monomial.powers i :=
  mul_pos (by exact_mod_cast hw) (Finset.prod_pos fun i _ => pow_pos (hz i) _)

private theorem weighted_sign {k : ℕ} (g : Fin k → List (Term 3)) (ws : List (Piece k)) (z : Fin 5 → ℝ)
    (hz : ∀ i, 0 < z i) (hu : 0 < slack.value z) (hw : ∀ w ∈ ws, 0 < w.monomial.coefficient)
    (hg : ∀ i, 0 ≤ value (z ∘ first) (g i)) :
    0 ≤ (total g ws).value z ∧ ((∃ w ∈ ws, 0 < value (z ∘ first) (g w.index)) → 0 < (total g ws).value z) := by
  induction ws with
  | nil => simp [total]
  | cons w ws ih =>
    have hc := term_pos w z hz (hw w List.mem_cons_self)
    have hp := pow_pos hu w.slackPower
    have hw' := mul_nonneg hc.le (mul_nonneg hp.le (hg w.index))
    specialize ih (fun u h => hw u (List.mem_cons_of_mem _ h))
    simp only [total,Expr.value,contribution_value]
    refine ⟨add_nonneg hw' ih.1,?_⟩
    rintro ⟨u,hm,hs⟩
    rcases List.mem_cons.mp hm with rfl | htail
    · exact add_pos_of_pos_of_nonneg (mul_pos hc (mul_pos hp hs)) ih.1
    · exact add_pos_of_nonneg_of_pos hw' (ih.2 ⟨u,htail,hs⟩)

def check {k : ℕ} (d D C : ℕ) (p : List (Term 5)) (g : Fin k → List (Term 3)) (ws : List (Piece k)) : Bool :=
  p.all (fun e => decide (e.powers 3+e.powers 4 ≤ D ∧ e.powers 4 ≤ C)) &&
    ws.all (fun w => decide (0 < w.monomial.coefficient)) && SectionExpression.check d (cleared D C p) (total g ws)

/-- The sparse harmonic coefficients certify both a weak sign and the strict sign of any active positive term. -/
theorem sign_of_check {k : ℕ} (d D C : ℕ) (p : List (Term 5)) (g : Fin k → List (Term 3)) (ws : List (Piece k))
    (hc : check d D C p g ws = true) (x z : Fin 5 → ℝ) (hz : Parameters x z)
    (hg : ∀ i, 0 ≤ value (z ∘ first) (g i)) :
    0 ≤ value x p ∧ ((∃ w ∈ ws, 0 < value (z ∘ first) (g w.index)) → 0 < value x p) := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  have he := SectionExpression.value_eq_of_check d _ _ hc.2 z
  rw [cleared_value D C p x z hz hc.1.1] at he
  have H := weighted_sign g ws z hz.positive hz.slack_pos hc.1.2 hg
  have hD : 0 < denominator.value z := by
    change 0 < (coordinate 2 : Expr 5).value z*((constant 1 : Expr 5).value z+(coordinate 3 : Expr 5).value z)
    simpa using mul_pos (hz.positive 2) (add_pos zero_lt_one (hz.positive 3))
  have hP := mul_pos (pow_pos hD D) (pow_pos (hz.positive 4) C)
  rw [← he] at H
  exact ⟨(mul_nonneg_iff_of_pos_left hP).1 H.1,fun h => (mul_pos_iff_of_pos_left hP).1 (H.2 h)⟩

end OMA.MDO4.HarmonicSection
