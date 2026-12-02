import MDO4.FacetBoundData
import MDO4.Gram
import MDO4.PairMarginal
import MDO4.ZeroDiagonal
import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1

/-! A positive certificate using Gram squares and atom bounds controls a signed unitary barycenter.
The PR facet with normal `(5, 1, -1, 2)` is an instance. -/

namespace OMA.MDO4.FacetBound

open scoped BigOperators ComplexConjugate

private theorem pair_eq_iff {p q a b : Fin 4} (h : p ≠ q) :
    ({p, q} : Finset (Fin 4)) = {a, b} ↔ (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
  constructor
  · intro he
    have hp : p ∈ ({a, b} : Finset (Fin 4)) := he ▸ (by simp)
    have hq : q ∈ ({a, b} : Finset (Fin 4)) := he ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with hp | hp <;> rcases hq with hq | hq <;> grind
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.pair_comm _ _

private theorem sum_pair_orders (g : Fin 4 → Fin 4 → ℝ) (p q : Fin 4) (h : p ≠ q) :
    (∑ a, ∑ b, if ({p, q} : Finset (Fin 4)) = {a, b} then g a b else 0) =
      g p q + g q p := by
  have hs (a : Fin 4) :
      (∑ b, if ({p, q} : Finset (Fin 4)) = {a, b} then g a b else 0) =
        (if a = p then g p q else 0) + (if a = q then g q p else 0) := by
    by_cases ha : a = p
    · subst a; simp [pair_eq_iff h, h]
    · by_cases hb : a = q
      · subst a; simp [pair_eq_iff h, h.symm]
      · simp [pair_eq_iff h, ha, hb]
  simp [hs, Finset.sum_add_distrib]

private theorem sum_by_single (w : Perm → ℝ) (p : Perm → Fin 4) (f : Fin 4 → ℝ) :
    (∑ σ, f (p σ) * w σ) = ∑ a, f a * (∑ σ, if p σ = a then w σ else 0) := by
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun σ _ => by simp)

private theorem sum_by_pair (w : Perm → ℝ) (p q : Perm → Fin 4)
    (h : ∀ σ, p σ ≠ q σ) (f : Fin 4 → ℝ) :
    (∑ a, ∑ b, f a * f b * (∑ σ, if ({p σ, q σ} : Finset (Fin 4)) = {a, b} then
        w σ else 0)) = 2 * ∑ σ, f (p σ) * f (q σ) * w σ := by
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  let g (a b : Fin 4) (σ : Perm) :=
    if ({p σ, q σ} : Finset (Fin 4)) = {a, b} then f a * f b * w σ else 0
  calc
    (∑ a, ∑ b, ∑ σ, g a b σ) = ∑ a, ∑ σ, ∑ b, g a b σ :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ σ, ∑ a, ∑ b, g a b σ := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro σ _
      dsimp only [g]
      rw [sum_pair_orders (fun a b => f a * f b * w σ) _ _ (h σ)]
      ring

private theorem gram_nonnegative (w : Perm → ℝ) (p q : Perm → Fin 4)
    (h : ∀ σ, p σ ≠ q σ) (x y : Fin 4 → ℂ) (f : Fin 4 → ℝ)
    (hp : ∀ a, (∑ σ, if p σ = a then w σ else 0) = Complex.normSq (x a))
    (hq : ∀ a, (∑ σ, if q σ = a then w σ else 0) = Complex.normSq (y a))
    (hpq : ∀ a b, a ≠ b →
      (∑ σ, if ({p σ, q σ} : Finset (Fin 4)) = {a, b} then w σ else 0) =
        Complex.normSq (x a * y b - x b * y a)) :
    0 ≤ (∑ σ, f (p σ) * w σ) * (∑ σ, f (q σ) * w σ) -
      ∑ σ, f (p σ) * f (q σ) * w σ := by
  rw [sum_by_single w p f, sum_by_single w q f]
  simp_rw [hp, hq]
  have hpq' (a b : Fin 4) :
      (∑ σ, if ({p σ, q σ} : Finset (Fin 4)) = {a, b} then w σ else 0) =
        Complex.normSq (x a * y b - x b * y a) := by
    by_cases hab : a = b
    · subst b
      have hn (σ : Perm) : ({p σ, q σ} : Finset (Fin 4)) ≠ {a} := by
        intro he
        have hc := congrArg Finset.card he
        simp [Finset.card_pair (h σ)] at hc
      simp [hn]
    · exact hpq a b hab
  have hsum := sum_by_pair w p q h f
  simp_rw [hpq'] at hsum
  have hgram := weighted_gram_identity x y f
  rw [hsum] at hgram
  nlinarith only [hgram, Complex.normSq_nonneg (∑ a, (f a : ℂ) * (x a * conj (y a)))]

private theorem inverse_pair_iff (σ : Perm) (i j a b : Fin 4) :
    ({σ.symm i, σ.symm j} : Finset (Fin 4)) = {a, b} ↔
      ({σ a, σ b} : Finset (Fin 4)) = {i, j} := by
  constructor
  · intro h
    simpa only [Finset.image_insert, Finset.image_singleton, Equiv.apply_symm_apply] using
      (congrArg (Finset.image σ) h).symm
  · intro h
    simpa only [Finset.image_insert, Finset.image_singleton, Equiv.symm_apply_apply] using
      (congrArg (Finset.image σ.symm) h).symm

private noncomputable def linValue (w : Perm → ℝ) (p : Linear) : ℝ :=
  ∑ σ, (p σ : ℝ) * w σ

private noncomputable def quadValue (w : Perm → ℝ) (p : Perm → Perm → ℝ) : ℝ :=
  ∑ σ, ∑ τ, p σ τ * (w σ * w τ)

private theorem quad_mul (w : Perm → ℝ) (p q : Linear) :
    quadValue w (fun s t => (mulLinear p q s t : ℝ)) = linValue w p * linValue w q := by
  simp only [quadValue, mulLinear, Int.cast_mul, linValue]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

private theorem quad_add (w : Perm → ℝ) (p q : Perm → Perm → ℝ) :
    quadValue w (p + q) = quadValue w p + quadValue w q := by
  simp [quadValue, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem quad_add_int (w : Perm → ℝ) (p q : Quadratic) :
    quadValue w (fun s t => ((p + q) s t : ℝ)) =
      quadValue w (fun s t => (p s t : ℝ)) + quadValue w (fun s t => (q s t : ℝ)) := by
  simp [quadValue, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem quad_sub (w : Perm → ℝ) (p q : Quadratic) :
    quadValue w (fun s t => ((p - q) s t : ℝ)) =
      quadValue w (fun s t => (p s t : ℝ)) - quadValue w (fun s t => (q s t : ℝ)) := by
  simp [quadValue, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem quad_scale (w : Perm → ℝ) (c : ℝ) (p : Perm → Perm → ℝ) :
    quadValue w (fun s t => c * p s t) = c * quadValue w p := by
  simp [quadValue, Finset.mul_sum, mul_assoc]

private theorem quad_scale_int (w : Perm → ℝ) (c : ℤ) (p : Quadratic) :
    quadValue w (fun s t => ((c • p) s t : ℝ)) = (c : ℝ) * quadValue w (fun s t => (p s t : ℝ)) := by
  simpa [Pi.smul_apply, zsmul_eq_mul] using
    quad_scale w c (fun s t => (p s t : ℝ))

private theorem quad_flip (w : Perm → ℝ) (p : Perm → Perm → ℝ) :
    quadValue w (fun s t => p t s) = quadValue w p := by
  unfold quadValue
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

private theorem unit_mass (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) :
    (∑ σ, weight U σ) = 1 := by
  exact OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U

private theorem lin_mass (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) :
    linValue (weight U) mass = 1 := by
  simpa [linValue, mass] using unit_mass U

private theorem lin_single (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (i a : Fin 4) :
    linValue (weight U) (single i a) = Complex.normSq (U.val i a) := by
  simpa [linValue, single, rowMarginal, apply_ite (Int.cast : ℤ → ℝ), ite_mul] using
    rowMarginal_eq_normSq U i a

private theorem lin_atom (w : Perm → ℝ) (σ : Perm) : linValue w (atomIndicator σ) = w σ := by
  simp [linValue, atomIndicator, apply_ite (Int.cast : ℤ → ℝ), ite_mul]

private theorem lin_pair (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (i j a b : Fin 4)
    (hij : i ≠ j) (hab : a ≠ b) :
    linValue (weight U) (pair i j a b) =
      Complex.normSq (U.val i a * U.val j b - U.val i b * U.val j a) := by
  simpa [linValue, pair, apply_ite (Int.cast : ℤ → ℝ), ite_mul] using
    pairMarginal_eq_normSq U i j a b hij hab

private theorem row_gram_nonnegative (U : unitary (Matrix (Fin 4) (Fin 4) ℂ))
    (i j : Fin 4) (hij : i ≠ j) (t : Fin 4 → ℤ) :
    0 ≤ linValue (weight U) (rowScore i t) * linValue (weight U) (rowScore j t) -
      linValue (weight U) (rowScore i t * rowScore j t) := by
  simpa only [linValue, rowScore, Pi.mul_apply, Int.cast_mul] using
    gram_nonnegative (weight U) (fun σ => σ i) (fun σ => σ j)
      (fun σ he => hij (σ.injective he)) (U.val i) (U.val j) (fun a => (t a : ℝ))
      (rowMarginal_eq_normSq U i) (rowMarginal_eq_normSq U j) (pairMarginal_eq_normSq U i j · · hij)

private theorem col_gram_nonnegative (U : unitary (Matrix (Fin 4) (Fin 4) ℂ))
    (i j : Fin 4) (hij : i ≠ j) (t : Fin 4 → ℤ) :
    0 ≤ linValue (weight U) (colScore i t) * linValue (weight U) (colScore j t) -
      linValue (weight U) (colScore i t * colScore j t) := by
  have single_inverse (k a : Fin 4) :
      (∑ σ : Perm, if σ.symm k = a then weight U σ else 0) =
        Complex.normSq (U.val a k) := by
    have h (σ : Perm) : σ.symm k = a ↔ σ a = k := σ.symm_apply_eq.trans eq_comm
    simpa only [rowMarginal, h] using rowMarginal_eq_normSq U a k
  have pair_inverse (a b : Fin 4) (hab : a ≠ b) :
      (∑ σ : Perm, if ({σ.symm i, σ.symm j} : Finset (Fin 4)) = {a, b} then
        weight U σ else 0) = Complex.normSq (U.val a i * U.val b j - U.val b i * U.val a j) := by
    simpa only [inverse_pair_iff, mul_comm (U.val a j) (U.val b i)] using
      pairMarginal_eq_normSq U a b i j hab hij
  simpa only [linValue, colScore, Pi.mul_apply, Int.cast_mul] using
    gram_nonnegative (weight U) (fun σ => σ.symm i) (fun σ => σ.symm j)
      (fun σ he => hij (σ.symm.injective he)) (U.val · i) (U.val · j) (fun a => (t a : ℝ))
      (single_inverse i) (single_inverse j) pair_inverse

private theorem term_nonnegative (U : unitary (Matrix (Fin 4) (Fin 4) ℂ))
    (T : Term) (hT : T.Valid) : 0 ≤ quadValue (weight U) (fun s t => (T.coeff s t : ℝ)) := by
  cases T with
  | single i a =>
    rw [Term.coeff, quad_mul, lin_mass, one_mul, lin_single]
    exact Complex.normSq_nonneg _
  | pair i j a b =>
    rw [Term.coeff, quad_mul, lin_mass, one_mul, lin_pair U i j a b hT.1 hT.2]
    exact Complex.normSq_nonneg _
  | cross i a j b =>
    rw [Term.coeff, quad_mul, lin_single, lin_single]
    exact mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  | rows i j t =>
    rw [Term.coeff, quad_sub, quad_mul, quad_mul, lin_mass, one_mul]
    exact row_gram_nonnegative U i j hT t
  | cols i j t =>
    rw [Term.coeff, quad_sub, quad_mul, quad_mul, lin_mass, one_mul]
    exact col_gram_nonnegative U i j hT t
  | atom σ ρ m n =>
    let b (r : Fin 4) := Complex.normSq (U.val (ρ r) (σ (ρ r)))
    have hb (r : Fin 4) : 0 ≤ b r := Complex.normSq_nonneg _
    have hcap : weight U σ ^ 2 ≤ ∏ r, b r :=
      (weight_sq_le_prod_normSq U σ).trans_eq
        (Equiv.prod_comp ρ (fun r => Complex.normSq (U.val r (σ r)))).symm
    have hxy : weight U σ ^ 2 ≤ (b 0 * b 1) * (b 2 * b 3) := by
      simpa only [Fin.prod_univ_four, mul_assoc] using hcap
    simpa only [Term.coeff, quad_add_int, quad_scale_int, quad_mul, lin_single, lin_mass,
      one_mul, lin_atom, Int.cast_pow, Int.cast_mul, Int.cast_ofNat, b] using
      (_root_.MDO4.term_bound_amgm (mul_nonneg (hb 0) (hb 1)) (mul_nonneg (hb 2) (hb 3))
        hxy (m : ℝ) (n : ℝ)).2

/-- The quadratic coefficient function of a real linear combination of certificate terms. -/
noncomputable def realCoeffSum (L : List (ℝ × Term)) (s t : Perm) : ℝ :=
  (L.map fun (c, T) => c * (T.coeff s t : ℝ)).sum

private theorem realCoeffSum_intCast (L : List (ℤ × Term)) (s t : Perm) :
    realCoeffSum (L.map fun e => ((e.1 : ℝ), e.2)) s t = (coeffSum L s t : ℝ) := by
  induction L with
  | nil => simp [realCoeffSum, coeffSum]
  | cons e L ih =>
    change (e.1 : ℝ) * (e.2.coeff s t : ℝ) +
        realCoeffSum (L.map fun a => ((a.1 : ℝ), a.2)) s t =
      ((e.1 * e.2.coeff s t + coeffSum L s t : ℤ) : ℝ)
    simp only [Int.cast_add, Int.cast_mul, ih]

private theorem certificate_nonnegative (U : unitary (Matrix (Fin 4) (Fin 4) ℂ))
    (L : List (ℝ × Term)) (hL : ∀ e ∈ L, 0 ≤ e.1 ∧ e.2.Valid) :
    0 ≤ quadValue (weight U) (realCoeffSum L) := by
  induction L with
  | nil => simp [quadValue, realCoeffSum]
  | cons e L ih =>
    have h := hL e (List.mem_cons_self)
    have he : realCoeffSum (e :: L) =
        (fun s t => e.1 * (e.2.coeff s t : ℝ)) + realCoeffSum L := rfl
    rw [he, quad_add, quad_scale]
    exact add_nonneg (mul_nonneg h.1 (term_nonnegative U e.2 h.2))
      (ih (fun f hf => hL f (List.mem_cons_of_mem _ hf)))

private theorem evaluate_identity (w g : Perm → ℝ) (rhs : Perm → Perm → ℝ)
    (h : ∀ s t, g s + g t = rhs s t + rhs t s) :
    (∑ σ, w σ) * (∑ σ, w σ * g σ) = quadValue w rhs := by
  let lhs : Perm → Perm → ℝ := fun _ t => g t
  have he : lhs + (fun s t => lhs t s) = rhs + (fun s t => rhs t s) := by
    funext s t
    change g t + g s = rhs s t + rhs t s
    rw [add_comm (g t), h]
  have hsym := congrArg (quadValue w) he
  simp only [quad_add, quad_flip] at hsym
  have hlhs : quadValue w lhs = (∑ σ, w σ) * (∑ σ, w σ * g σ) := by
    rw [Finset.sum_mul]
    simp only [quadValue, lhs, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  linarith only [hsym, hlhs]

/-- A real gap with a valid positive certificate has nonnegative signed mean. -/
theorem signed_real_gap_nonnegative_of_certificate
    (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (g : Perm → ℝ) (L : List (ℝ × Term))
    (hL : ∀ e ∈ L, 0 ≤ e.1 ∧ e.2.Valid)
    (h : ∀ s t, g s + g t = realCoeffSum L s t + realCoeffSum L t s) :
    0 ≤ ∑ σ, weight U σ * g σ := by
  have hn := certificate_nonnegative U L hL
  rwa [← evaluate_identity (weight U) g (realCoeffSum L) h, unit_mass, one_mul] at hn

/-- Exact integer coefficient checks suffice for an integer gap with positive denominator. -/
theorem signed_gap_nonnegative_of_certificate
    (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (g : Linear) (d : ℤ) (hd : 0 < d)
    (L : List (ℤ × Term)) (hL : ∀ e ∈ L, 0 ≤ e.1 ∧ e.2.Valid)
    (h : ∀ s t, d * (g s + g t) = coeffSum L s t + coeffSum L t s) :
    0 ≤ ∑ σ, weight U σ * (g σ : ℝ) := by
  let R := L.map fun e => ((e.1 : ℝ), e.2)
  have hR : ∀ e ∈ R, 0 ≤ e.1 ∧ e.2.Valid := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    refine ⟨?_, (hL a ha).2⟩
    change (0 : ℝ) ≤ (a.1 : ℝ)
    exact_mod_cast (hL a ha).1
  have hCoeff (s t : Perm) : ((d * g s : ℤ) : ℝ) + ((d * g t : ℤ) : ℝ) =
      realCoeffSum R s t + realCoeffSum R t s := by
    simpa [R, realCoeffSum_intCast, Int.cast_add, Int.cast_mul, mul_add] using
      congrArg (Int.cast : ℤ → ℝ) (h s t)
  have hn := signed_real_gap_nonnegative_of_certificate U (fun σ => (d * g σ : ℤ)) R hR hCoeff
  apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < d by exact_mod_cast hd)).mp
  calc
    0 ≤ ∑ σ, weight U σ * ((d * g σ : ℤ) : ℝ) := hn
    _ = (d : ℝ) * ∑ σ, weight U σ * (g σ : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun σ _ => by rw [Int.cast_mul, mul_left_comm])

/-- A positive certificate for the support gap gives an upper bound on the weighted score. -/
theorem signed_score_le_of_real_certificate
    (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (score : Perm → ℝ) (height : ℝ)
    (L : List (ℝ × Term)) (hL : ∀ e ∈ L, 0 ≤ e.1 ∧ e.2.Valid)
    (h : ∀ s t, (height - score s) + (height - score t) =
      realCoeffSum L s t + realCoeffSum L t s) :
    (∑ σ, weight U σ * score σ) ≤ height := by
  have hn := signed_real_gap_nonnegative_of_certificate U (fun σ => height - score σ) L hL h
  simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, unit_mass, one_mul, sub_nonneg]
    using hn

/-- The lifted vertex score appearing in the four-dimensional H2 support test. -/
noncomputable def liftedScore (i j l : Fin 4) (c : Fin 4 → ℂ)
    (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (σ : Perm) : ℝ :=
  let P := c (σ i) * (1 + c (σ j))
  f (P, P * c (σ l))

/-- The H2 support inequality for any lifted vertex score with a positive certificate. -/
theorem lifted_facet_bound_of_certificate
    (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (i j l : Fin 4) (c : Fin 4 → ℂ)
    (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (s : Perm) (L : List (ℝ × Term))
    (hL : ∀ e ∈ L, 0 ≤ e.1 ∧ e.2.Valid)
    (h : ∀ σ τ, (liftedScore i j l c f s - liftedScore i j l c f σ) +
      (liftedScore i j l c f s - liftedScore i j l c f τ) =
        realCoeffSum L σ τ + realCoeffSum L τ σ) :
    (∑ σ, weight U σ * liftedScore i j l c f σ) ≤ liftedScore i j l c f s :=
  signed_score_le_of_real_certificate U (liftedScore i j l c f) (liftedScore i j l c f s) L hL h

/-- The unitary barycenter lies on or below the PR supporting plane. -/
theorem signed_height_le (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) :
    (∑ σ : Perm, weight U σ * (_root_.MDO4.Certificate.height σ : ℝ)) ≤ 4 := by
  have h := signed_gap_nonnegative_of_certificate U gap 16 (by decide) terms terms_valid
    coefficient_identity
  simpa only [gap, Int.cast_sub, Int.cast_ofNat, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, unit_mass, one_mul, sub_nonneg] using h

theorem signed_score_le (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) :
    (∑ σ : Perm, weight U σ * _root_.MDO4.Certificate.score (_root_.MDO4.Certificate.vertex σ))
      ≤ 4 := by
  simpa only [_root_.MDO4.Certificate.score_eq_height] using signed_height_le U

end OMA.MDO4.FacetBound
