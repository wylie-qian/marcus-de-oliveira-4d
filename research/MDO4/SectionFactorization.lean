import MDO4.SectionPolynomial
import MDO4.KroneckerCertificate

/-! Exact finite factor tables and positivity of their restrictions to a budget ray. -/
namespace OMA.MDO4.SectionFactorization

open MvPolynomial PolynomialBounds SectionPolynomial
variable {s : ℕ}

/-- Largest exponent of a given coordinate in a finite table. -/
def exponentBound (i : Fin s) : List (Term s) → ℕ
  | [] => 0
  | t :: l => max (t.powers i) (exponentBound i l)

private theorem powers_le (i : Fin s) (l : List (Term s)) (t : Term s) (ht : t ∈ l) :
    t.powers i ≤ exponentBound i l := by
  induction l with
  | nil => simp at ht
  | cons u l ih =>
    rcases List.mem_cons.mp ht with rfl | hm
    · exact le_max_left _ _
    · exact (ih hm).trans (le_max_right _ _)

/-- The largest tabulated exponent bounds the degree of the resulting polynomial. -/
theorem degree_le_exponentBound (i : Fin s) (l : List (Term s)) :
    (polynomial l).degreeOf i ≤ exponentBound i l :=
  degreeOf_polynomial_le l i _ (powers_le i l)

private noncomputable def productPolynomial (fs : List (List (Term s))) :=
  (fs.map polynomial).prod

private def combinedMass (fs : List (List (Term s))) : ℕ := (fs.map mass).prod

private def combinedDegree (i : Fin s) (fs : List (List (Term s))) : ℕ :=
  (fs.map (exponentBound i)).sum

private def testBase (l : List (Term s)) (fs : List (List (Term s))) : ℤ :=
  ((mass l + combinedMass fs + 1 : ℕ) : ℤ)

private theorem product_bound (fs : List (List (Term s))) :
    Majorized (productPolynomial fs) (combinedMass fs) := by
  induction fs with
  | nil => exact PolynomialBounds.one
  | cons a fs ih => exact PolynomialBounds.mul (majorized_polynomial a) ih

private theorem product_degree (i : Fin s) (fs : List (List (Term s))) :
    (productPolynomial fs).degreeOf i ≤ combinedDegree i fs := by
  induction fs with
  | nil => simp [productPolynomial, combinedDegree]
  | cons a fs ih =>
    exact (degreeOf_mul_le i _ _).trans (Nat.add_le_add
      (degreeOf_polynomial_le a i _ (powers_le i a)) ih)

private theorem eval_product (x : Fin s → ℤ) (fs : List (List (Term s))) :
    MvPolynomial.eval x (productPolynomial fs) = (fs.map (value x)).prod := by
  simp [productPolynomial, map_list_prod, Function.comp_def, eval_polynomial]

/-- Verify a proposed factorization with finite integer arithmetic at a degree-dependent point. -/
def check (d : ℕ) (l : List (Term s)) (fs : List (List (Term s))) : Bool :=
  let x := fun i : Fin s => (testBase l fs)^((d+1)^i.val)
  decide (∀ i, exponentBound i l ≤ d ∧ combinedDegree i fs ≤ d) &&
    decide (value x l = (fs.map (value x)).prod)

theorem polynomial_product_of_check (d : ℕ) (l : List (Term s)) (fs : List (List (Term s)))
    (hc : check d l fs = true) : polynomial l = (fs.map polynomial).prod := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨bounds, he⟩ := hc
  change polynomial l = productPolynomial fs
  apply KroneckerCertificate.eq_of_kronecker_eval_eq d _ _ (b := testBase l fs)
  · dsimp only [testBase]
    positivity
  · exact fun i => (degreeOf_polynomial_le l i _ (powers_le i l)).trans (bounds i).1
  · exact fun i => (product_degree i fs).trans (bounds i).2
  · intro m
    have h := (abs_sub _ _).trans (add_le_add (abs_coeff_le (majorized_polynomial l) m)
      (abs_coeff_le (product_bound fs) m))
    exact h.trans_lt (by simp [testBase])
  · rw [eval_polynomial, eval_product]
    exact he

private theorem eval₂_product {R : Type*} [CommRing R] (x : Fin s → R) (fs : List (List (Term s))) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) x (fs.map polynomial).prod = (fs.map (value x)).prod := by
  induction fs with
  | nil => simp
  | cons g fs ih => simp only [List.map_cons, List.prod_cons, map_mul, eval₂_polynomial, ih]

/-- The factorization holds at every assignment in every commutative ring. -/
theorem value_product_of_check {R : Type*} [CommRing R] (d : ℕ) (l : List (Term s))
    (fs : List (List (Term s))) (hc : check d l fs = true) (x : Fin s → R) :
    value x l = (fs.map (value x)).prod := by
  rw [← eval₂_polynomial, polynomial_product_of_check d l fs hc, eval₂_product]

/-- Finite evaluation commutes with a change of coefficient ring. -/
theorem map_value {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : Fin s → R)
    (l : List (Term s)) : f (value x l) = value (f ∘ x) l := by
  induction l with
  | nil => exact map_zero f
  | cons t l ih => simp only [value, map_add, map_mul, map_intCast, map_prod, map_pow, ih, Function.comp_apply]

private theorem continuous_scaled_value (l : List (Term s)) (y : Fin s → ℝ) :
    Continuous (fun t : ℝ => value (fun i => t*y i) l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    change Continuous (fun t : ℝ => (a.coefficient : ℝ)*(∏ i, (t*y i)^a.powers i) + value (fun i => t*y i) l)
    exact (continuous_const.mul (continuous_finsetProd _ fun i _ =>
      (continuous_id.mul continuous_const).pow _)).add ih

/-- A real factor positive at the origin stays positive on any ray along which its product is positive. -/
theorem factor_pos_on_ray (d : ℕ) (l : List (Term s)) (fs : List (List (Term s)))
    (hcheck : check d l fs = true) (f : List (Term s)) (hf : f ∈ fs)
    (h₀ : 0 < value (fun _ : Fin s => (0:ℝ)) f)
    (y : Fin s → ℝ) (hprod : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < value (fun i => t*y i) l) :
    0 < value y f := by
  let F := fun t : ℝ => value (fun i => t*y i) f
  have hstart : 0 < F 0 := by simpa [F] using h₀
  have hroot (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : F t ≠ 0 := by
    intro hz
    have hpos := hprod t ht
    rw [value_product_of_check d l fs hcheck] at hpos
    have hm : (0:ℝ) ∈ fs.map (value (fun i => t*y i)) := List.mem_map.mpr ⟨f,hf,hz⟩
    exact hpos.ne' (List.prod_eq_zero hm)
  have hend : 0 < F 1 := by
    by_contra! hn
    obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1)
      (continuous_scaled_value f y).continuousOn (show 0 ∈ Set.Icc (F 1) (F 0) from ⟨hn, hstart.le⟩)
    exact hroot t ht hz
  simpa [F] using hend

end OMA.MDO4.SectionFactorization
