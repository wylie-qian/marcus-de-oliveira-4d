import MDO4.SectionAxisDegrees
import MDO4.SpectralCoefficientBound
import MDO4.KroneckerSlices
import MDO4.MixedCycleThirdValues

/-! The third mixed five-cycle section from seven exact determinant values. -/

namespace OMA.MDO4.MixedCycleThirdPolynomial

open scoped Matrix
open MvPolynomial PolynomialBounds
open MixedCycleThirdValues (axes base factor heightPart cubicPart signedPart checked samplePoint)
open SpectralCubic (quadratic)
open SpectralCoefficientBound (sectionGap)
open SpectralEliminant (eliminant)
open TripleKroneckerValue (gap)

def axisEmbedding : Fin 6 ↪ Fin 13 := ⟨axes, by decide +kernel⟩

theorem map_factor {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 6 → R) :
    φ (factor x) = factor (φ ∘ x) := by
  simp only [factor, cubicPart, heightPart, signedPart, Function.comp_apply, map_add, map_sub,
    map_mul, map_pow, map_one, map_ofNat]

private abbrev P := MvPolynomial (Fin 6) ℤ

private def delta (i j : Fin 6) : ℕ := if i = j then 1 else 0

private theorem sum_delta (i : Fin 6) : delta i 0 + delta i 1 + delta i 2 + delta i 3 + delta i 4 + delta i 5 = 1 := by
  fin_cases i <;> decide +kernel

private theorem degree_add {i : Fin 6} {p q : P} {b c : ℕ}
    (hp : p.degreeOf i ≤ b) (hq : q.degreeOf i ≤ c) : (p+q).degreeOf i ≤ b+c :=
  (degreeOf_add_le i p q).trans (max_le (hp.trans (Nat.le_add_right _ _)) (hq.trans (Nat.le_add_left _ _)))

private theorem degree_add_same {i : Fin 6} {p q : P} {b : ℕ}
    (hp : p.degreeOf i ≤ b) (hq : q.degreeOf i ≤ b) : (p+q).degreeOf i ≤ b :=
  (degreeOf_add_le i p q).trans (max_le hp hq)

private theorem degree_mul {i : Fin 6} {p q : P} {b c : ℕ}
    (hp : p.degreeOf i ≤ b) (hq : q.degreeOf i ≤ c) : (p*q).degreeOf i ≤ b+c :=
  (degreeOf_mul_le i p q).trans (Nat.add_le_add hp hq)

private theorem degree_sub_same {i : Fin 6} {p q : P} {b : ℕ}
    (hp : p.degreeOf i ≤ b) (hq : q.degreeOf i ≤ b) : (p-q).degreeOf i ≤ b :=
  (degreeOf_sub_le i p q).trans (max_le hp hq)

private theorem factor_degree (i : Fin 6) : (factor (X : Fin 6 → P)).degreeOf i ≤ 2 := by
  have hX (j : Fin 6) : (X j : P).degreeOf i ≤ delta i j := by simp [degreeOf_X, delta]
  have h1 : (1 : P).degreeOf i ≤ 0 := by simp
  have h4 : (4 : P).degreeOf i ≤ 0 := by
    rw [show (4 : P) = C (4 : ℤ) from by norm_num, degreeOf_C]
  let z := delta i 1 + delta i 2 + delta i 4 + delta i 5
  let w := z + delta i 3
  have hp₀ : (heightPart (X 1 : P) (X 2) (X 4) (X 5)).degreeOf i ≤ z := by
    unfold heightPart
    apply degree_add_same
    · exact (degree_mul (degree_mul (degree_add h1 (hX 1)) (degree_add h1 (hX 2)))
        (degree_add (degree_add h1 (hX 4)) (hX 5))).trans (by dsimp [z]; omega)
    · exact (degree_mul (degree_mul (degree_add (degree_add h1 (hX 1)) (hX 2)) (hX 4))
        (hX 5)).trans (by dsimp [z]; omega)
  have hp : (cubicPart (X 1 : P) (X 2) (X 3) (X 4) (X 5)).degreeOf i ≤ w := by
    unfold cubicPart
    apply degree_add_same (hp₀.trans (Nat.le_add_right _ _))
    exact (degree_mul (degree_mul (hX 3) (degree_add (degree_add h1 (hX 1)) (hX 5)))
      (degree_add (degree_add h1 (hX 2)) (hX 4))).trans (by dsimp [w,z]; omega)
  have hprod : (4*(X 1 : P)*X 2*X 3*X 4*X 5).degreeOf i ≤ w :=
    (degree_mul (degree_mul (degree_mul (degree_mul (degree_mul h4 (hX 1)) (hX 2)) (hX 3))
      (hX 4)) (hX 5)).trans (by dsimp [w,z]; omega)
  have ha₂ : ((X 0 : P)^2).degreeOf i ≤ 2*delta i 0 :=
    (degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left _ (hX 0))
  have hr : (signedPart (X 0 : P) (X 1) (X 2) (X 3) (X 4) (X 5)).degreeOf i ≤ 2*delta i 0+w := by
    unfold signedPart
    apply degree_add_same
    · exact (degree_mul (degree_add h1 (hX 0)) (degree_sub_same hp hprod)).trans (by omega)
    · exact (degree_mul (degree_mul ha₂ (hX 3)) hp₀).trans (by dsimp [w]; omega)
  have hsum := sum_delta i
  exact (degree_mul hp hr).trans (by dsimp [w,z]; omega)

private theorem factor_majorized : Majorized (factor (X : Fin 6 → P)) 1704 := by
  have hx (i : Fin 6) : Majorized (X i : P) 1 := variable_bound i
  have h1 : Majorized (1 : P) 1 := PolynomialBounds.one
  have h4 : Majorized (4 : P) 4 := by simpa using (natConstant (ι := Fin 6) 4)
  have hP₀ : Majorized (heightPart (X 1 : P) (X 2) (X 4) (X 5)) 15 :=
    PolynomialBounds.add (mul (mul (PolynomialBounds.add h1 (hx 1)) (PolynomialBounds.add h1 (hx 2)))
      (PolynomialBounds.add (PolynomialBounds.add h1 (hx 4)) (hx 5)))
      (mul (mul (PolynomialBounds.add (PolynomialBounds.add h1 (hx 1)) (hx 2)) (hx 4)) (hx 5))
  have hP : Majorized (cubicPart (X 1 : P) (X 2) (X 3) (X 4) (X 5)) 24 :=
    PolynomialBounds.add hP₀ (mul (mul (hx 3) (PolynomialBounds.add (PolynomialBounds.add h1 (hx 1)) (hx 5)))
      (PolynomialBounds.add (PolynomialBounds.add h1 (hx 2)) (hx 4)))
  have hprod : Majorized (4*(X 1 : P)*X 2*X 3*X 4*X 5) 4 :=
    mul (mul (mul (mul (mul h4 (hx 1)) (hx 2)) (hx 3)) (hx 4)) (hx 5)
  have hR : Majorized (signedPart (X 0 : P) (X 1) (X 2) (X 3) (X 4) (X 5)) 71 :=
    PolynomialBounds.add (mul (PolynomialBounds.add h1 (hx 0)) (PolynomialBounds.sub hP hprod))
      (mul (mul (PolynomialBounds.pow (hx 0) 2) (hx 3)) hP₀)
  exact mul hP hR

private theorem square_degree (i : Fin 6) : (-(432 : P)*(factor X)^2).degreeOf i ≤ 6 := by
  have h : ((factor X : P)^2).degreeOf i ≤ 4 := (degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left _ (factor_degree i))
  rw [show -(432 : P) = C (-432 : ℤ) from by norm_num]
  exact (degreeOf_C_mul_le _ i _).trans (h.trans (by decide))

private theorem difference_bound (m : Fin 6 →₀ ℕ) {b b₀ : ℤ}
    (h₀ : |coeff m (eliminant (sectionGap axes))| ≤ b₀) (hb : b₀+432*1704^2 < b) :
    |coeff m (eliminant (sectionGap axes)) - coeff m (-(432 : P)*(factor X)^2)| < b := by
  have h : Majorized (-(432 : P)*(factor X)^2) (432*1704^2) := by
    rw [show -(432 : P) = C (-432 : ℤ) from by norm_num]
    exact mul (intConstant (-432 : ℤ)) (PolynomialBounds.pow factor_majorized 2)
  exact (abs_sub _ _).trans_lt ((add_le_add h₀ (abs_coeff_le h m)).trans_lt hb)

/-- The seven checked samples recover the full six-variable matching square. -/
theorem square_of_checked {b₀ : ℤ} (hsize : b₀+432*1704^2 < base)
    (h₀ : ∀ m : Fin 6 →₀ ℕ, |coeff m (eliminant (sectionGap axes))| ≤ b₀)
    (h : ∀ j, checked j) :
    eliminant (sectionGap axes) = -(432 : P)*(factor X)^2 := by
  apply KroneckerSlices.eq_of_slices (d := 6) _ _ (show 0 < base by decide +kernel)
    (SectionAxisDegrees.eliminant_degreeOf_le_six axes) square_degree
    (fun m => difference_bound m (h₀ m) hsize) (fun j => (j.val : ℤ))
  · intro i j he
    exact Fin.ext (Int.ofNat.inj he)
  intro j
  let v := samplePoint j
  let g := gap axes v
  obtain ⟨hK, hd⟩ := h j
  have he : MvPolynomial.eval v ∘ sectionGap axes = g := by
    funext k
    simp [sectionGap, g, gap, map_sum]
  have hX : MvPolynomial.eval v ∘ (X : Fin 6 → P) = v := by
    funext k
    exact eval_X k
  change MvPolynomial.eval v (eliminant (sectionGap axes)) = MvPolynomial.eval v (-(432 : P)*(factor X)^2)
  rw [SpectralEliminant.map_eliminant, he, map_mul, map_neg, map_ofNat, map_pow, map_factor, hX]
  exact ReducedHeightValue.eliminant_eq_of_reduced axes v (factor v) hK hd

end OMA.MDO4.MixedCycleThirdPolynomial
