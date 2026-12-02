import MDO4.CrossedScalePolynomial
import MDO4.HessianMatchingFamily
import MDO4.SectionBudget

/-! A simple positive radial root on a connected parameter space gives a matching exclusion. -/

namespace OMA.MDO4.HessianRadialFamily

open scoped BigOperators Matrix Polynomial Topology
open Matrix Polynomial SpectralCubic QuadraticForm Filter Set
open BlockGapCoordinates (exceptionalInt ordinaryInt)
open SpectralMatching (basisIndex hessian)
open SpectralRootOrder (clearedHessian)
open SpectralTangent (heightScore)
open CrossedScalePolynomial (scale)
open SectionPolynomial (Term value)

variable {s : ℕ}

/-- The normalized matching gap evaluated at the ordinary coefficients. -/
def gap {R : Type*} [CommRing R] (axes : Fin s → Fin 13) (x : Fin s → R) (i : Fin 14) : R :=
  (exceptionalInt (basisIndex i) : R) + ∑ j, x j * (ordinaryInt (axes j) (basisIndex i) : R)

theorem eval_section_gap {R : Type*} [CommRing R] (axes : Fin s → Fin 13) (x : Fin s → R) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) x ∘ SpectralCoefficientBound.sectionGap axes = gap axes x := by
  funext i
  simp only [gap, SpectralCoefficientBound.sectionGap, Function.comp_apply, map_add, map_sum,
    map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Int.coe_castRingHom]

theorem map_gap {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    (axes : Fin s → Fin 13) (x : Fin s → R) : f ∘ gap axes x = gap axes (f ∘ x) := by
  funext i
  simp [gap, map_sum, Function.comp_apply]

/-- The real matrix obtained after clearing the denominator of the cubic height. -/
noncomputable def clearedReal (g : Fin 14 → ℝ) : Matrix (Fin 14) (Fin 14) ℝ :=
  hessian (cubic g • ones - (3 * quadratic g) • g)

private noncomputable def line (S : Finset (Fin s)) (x : Fin s → ℝ) (r : ℝ) : Fin s → ℝ[X] :=
  scale S (C ∘ x) (C r + X)

private noncomputable def curve (axes : Fin s → Fin 13) (S : Finset (Fin s)) (x : Fin s → ℝ) (r : ℝ) :
    Fin 14 → ℝ[X] := gap axes (line S x r)

private theorem eval_curve (axes : Fin s → Fin 13) (S : Finset (Fin s)) (x : Fin s → ℝ) (r t : ℝ) :
    evalRingHom t ∘ curve axes S x r = gap axes (scale S x (r+t)) := by
  have hc : evalRingHom t ∘ (C ∘ x) = x := by funext i; simp [Function.comp_apply]
  rw [curve, map_gap]
  unfold line
  rw [CrossedScalePolynomial.map_scale, hc]
  change gap axes (scale S x ((C r + X).eval t)) = _
  simp

private theorem eval_quadratic (g : Fin 14 → ℝ[X]) (t : ℝ) :
    evalRingHom t (quadratic g) = quadratic (evalRingHom t ∘ g) := by
  rw [quadratic, SpectralEliminant.map_polar]
  congr 1
  funext i
  simp [ones]

private noncomputable def radial (S : Finset (Fin s)) (l : List (Term s)) (x : Fin s → ℝ) : ℝ[X] :=
  C 4 * CrossedScalePolynomial.polynomial S l x

private theorem shifted_eq (S : Finset (Fin s)) (l : List (Term s)) (x : Fin s → ℝ) (r : ℝ) :
    SignedRadialRoot.shifted (radial S l x) r = 4 * value (line S x r) l := by
  let F := Polynomial.compRingHom (C r + X)
  have h : F ∘ (C ∘ x) = C ∘ x := by funext i; exact C_comp
  change (C 4 * CrossedScalePolynomial.polynomial S l x).comp (C r + X) = _
  rw [mul_comp, C_comp]
  change C 4 * F (value (scale S (C ∘ x) X) l) = 4 * value (line S x r) l
  rw [SectionFactorization.map_value, CrossedScalePolynomial.map_scale, h]
  rw [show F X = C r + X from X_comp]
  change C 4 * value (line S x r) l = _
  rw [C_ofNat]

private theorem determinant_eq (axes : Fin s → Fin 13) (S : Finset (Fin s))
    (l : List (Term s)) (x : Fin s → ℝ) (r : ℝ)
    (hSquare : SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes) =
      -(432 : MvPolynomial (Fin s) ℤ) * (SectionPolynomial.polynomial l)^2) :
    (clearedHessian (curve axes S x r)).det =
      (SignedRadialRoot.shifted (radial S l x) r)^2 * (-(3 : ℝ[X])^14 * (quadratic (curve axes S x r))^12) := by
  apply SpectralTangent.cleared_det_of_eliminant_square
  have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom ℝ[X]) (line S x r)) hSquare
  rw [SpectralEliminant.map_eliminant, eval_section_gap, map_mul, map_neg, map_ofNat, map_pow,
    SectionPolynomial.eval₂_polynomial] at h
  change SpectralEliminant.eliminant (curve axes S x r) = _ at h
  rw [h, shifted_eq]
  ring

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
/-- The positive root selected by a fixed coefficient sign transition has no real matching lift
when the two nonsingular reference samples have negative indices differing by two. -/
theorem no_matching_lift {B : Type*} [TopologicalSpace B] [PreconnectedSpace B]
    (axes : Fin s → Fin 13) (S : Finset (Fin s)) (l : List (Term s)) (d pivot : ℕ)
    (hd : ∀ t ∈ l, CrossedScalePolynomial.degree S t ≤ d) (hpivot : 0 < pivot)
    (hSquare : SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes) =
      -(432 : MvPolynomial (Fin s) ℤ) * (SectionPolynomial.polynomial l)^2)
    (x : B → Fin s → ℝ) (hx : Continuous x)
    (shape : ∀ b, SignedRadialRoot.Shape (CrossedScalePolynomial.polynomial S l (x b)) pivot)
    (hk : ∀ b, quadratic (gap axes (scale S (x b) (SignedRadialRoot.root (shape b)))) ≠ 0)
    (ref : B)
    (href : (hessian (heightScore (gap axes (scale S (x ref) (SignedRadialRoot.root (shape ref)))))).charpoly.coeff 2 < 0)
    (δ η : ℝ) (hη : η ∈ Ioo 0 δ) (hδ : δ ≤ SignedRadialRoot.root (shape ref))
    (hNear : ∀ t : ℝ, |t| < δ →
      quadratic (gap axes (scale S (x ref) (SignedRadialRoot.root (shape ref)+t))) ≠ 0)
    (m n : ℕ) (hJump : m+2 = n ∨ n+2 = m)
    (hleft : sigNeg (clearedReal (gap axes (scale S (x ref) (SignedRadialRoot.root (shape ref)-η)))).toQuadraticForm' = m)
    (hright : sigNeg (clearedReal (gap axes (scale S (x ref) (SignedRadialRoot.root (shape ref)+η)))).toQuadraticForm' = n)
    (b : B) :
    ¬ ∃ z : Fin 14 → ℂ, (fun i => (z i).re) = heightScore (gap axes (scale S (x b) (SignedRadialRoot.root (shape b)))) ∧
      hessian z *ᵥ z = 0 := by
  let p (b : B) := CrossedScalePolynomial.polynomial S l (x b)
  let R (b : B) := SignedRadialRoot.root (shape b)
  let G (b : B) := curve axes S (x b) (R b)
  let Q (b : B) := SignedRadialRoot.shifted (radial S l (x b)) (R b)
  have hC (j : ℕ) : Continuous (fun b : B => (p b).coeff j) :=
    CrossedScalePolynomial.continuous_coeff S l x hx j
  have hD (b : B) : (p b).natDegree < d+1 :=
    (CrossedScalePolynomial.natDegree_le S l _ d hd).trans_lt (Nat.lt_succ_self d)
  have hR : Continuous R := SignedRadialRoot.continuous_root p shape hpivot
    (SignedRadialRoot.continuous_eval p _ hD hC)
  have hG : Continuous (fun u : B × ℝ => evalRingHom u.2 ∘ G u.1) := by
    dsimp only [G]
    simp_rw [eval_curve]
    have hs : Continuous (fun u : B × ℝ => scale S (x u.1) (R u.1+u.2)) := by
      apply continuous_pi
      intro i
      have hci : Continuous (fun u : B × ℝ => x u.1 i) := (continuous_apply i).comp (hx.comp continuous_fst)
      have htime : Continuous (fun u : B × ℝ => R u.1+u.2) := (hR.comp continuous_fst).add continuous_snd
      by_cases hi : i ∈ S
      · simp only [scale, if_pos hi]
        exact continuous_mul.comp (htime.prodMk hci)
      · simpa only [scale, if_neg hi] using hci
    apply continuous_pi
    intro i
    exact continuous_const.add (continuous_finsetSum _ fun j _ => ((continuous_apply j).comp hs).mul continuous_const)
  have hQroot (b : B) : (radial S l (x b)).eval (R b) = 0 := by
    simp [radial, R, SignedRadialRoot.eval_root]
  have hQ : Continuous (fun u : B × ℝ => (Q u.1).divX.eval u.2) := by
    apply SignedRadialRoot.continuous_shifted_divX (fun b => radial S l (x b)) (d := d+1) (r := R)
    · intro b
      rw [radial, Polynomial.natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (by norm_num : (4 : ℝ) ≠ 0))]
      exact hD b
    · intro j
      simp only [radial, coeff_C_mul]
      exact continuous_const.mul (hC j)
    · exact hR
    · exact hQroot
  have hdet (a : B) : (clearedHessian (G a)).det = (Q a)^2 * (-(3 : ℝ[X])^14 * (quadratic (G a))^12) :=
    determinant_eq axes S l _ _ hSquare
  have hzero (a : B) : (Q a).coeff 0 = 0 := by
    dsimp only [Q]
    rw [SignedRadialRoot.shifted_coeff_zero, hQroot]
  have hsimple (a : B) : (Q a).coeff 1 ≠ 0 := by
    dsimp only [Q]
    rw [SignedRadialRoot.shifted_coeff_one, radial, derivative_C_mul, eval_mul, eval_C]
    exact mul_ne_zero (by norm_num) (SignedRadialRoot.derivative_root_neg (shape a) hpivot).ne
  have hK (a : B) : quadratic (evalRingHom 0 ∘ G a) ≠ 0 := by
    simpa only [G, eval_curve, add_zero] using hk a
  have hRef : (hessian (heightScore (evalRingHom 0 ∘ G ref))).charpoly.coeff 2 < 0 := by
    simpa only [G, eval_curve, add_zero] using href
  let A (t : ℝ) := (clearedHessian (G ref)).map (evalRingHom t)
  have hA (t : ℝ) : A t = clearedReal (gap axes (scale S (x ref) (R ref+t))) := by
    dsimp only [A, G]
    rw [HessianMatchingFamily.eval_cleared, eval_curve]
    rfl
  have hsym (t : ℝ) : (A t).IsSymm := by
    rw [hA]
    exact SpectralCubic.hessian_transpose _
  have hcont : Continuous A := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact Polynomial.continuous _
  have hnonzero (t : ℝ) (ht : t ≠ 0) (htδ : |t| < δ) : (A t).det ≠ 0 := by
    have htpos : 0 < R ref+t := by linarith only [(abs_lt.mp htδ).1, hδ]
    have hq : evalRingHom t (Q ref) ≠ 0 := by
      change (SignedRadialRoot.shifted (radial S l (x ref)) (R ref)).eval t ≠ 0
      rw [SignedRadialRoot.eval_shifted, radial, eval_mul, eval_C]
      apply mul_ne_zero (by norm_num)
      intro hz
      have he := SignedRadialRoot.root_eq (shape ref) hpivot htpos hz
      change R ref = R ref+t at he
      exact ht (by linarith only [he])
    change ((evalRingHom t).mapMatrix (clearedHessian (G ref))).det ≠ 0
    rw [← RingHom.map_det, hdet]
    simp only [map_mul, map_pow, map_neg, map_ofNat, eval_quadratic, G, eval_curve]
    exact mul_ne_zero (pow_ne_zero _ hq) (mul_ne_zero (by norm_num) (pow_ne_zero _ (hNear t htδ)))
  have hLeft : ∃ᶠ t in 𝓝[>] (0 : ℝ), sigNeg (A (-t)).toQuadraticForm' = m := by
    apply HessianMatchingFamily.frequently_of_seed (fun t => A (-t)) (hcont.comp continuous_neg)
      (fun t => hsym (-t)) (hη.1.trans hη.2) hη
    · intro t ht
      exact hnonzero (-t) (neg_ne_zero.mpr ht.1.ne') (by rw [abs_neg, abs_of_pos ht.1]; exact ht.2)
    · rw [hA, ← sub_eq_add_neg]
      exact hleft
  have hRight : ∃ᶠ t in 𝓝[>] (0 : ℝ), sigNeg (A t).toQuadraticForm' = n := by
    apply HessianMatchingFamily.frequently_of_seed A hcont hsym (hη.1.trans hη.2) hη
    · intro t ht
      exact hnonzero t ht.1.ne' (by rw [abs_of_pos ht.1]; exact ht.2)
    · rw [hA]
      exact hright
  have h := HessianMatchingFamily.no_matching_lift_with_indices G Q hG hQ hdet hzero hsimple hK
    ref hRef m n hJump hLeft hRight b
  simpa only [G, eval_curve, add_zero] using h

end OMA.MDO4.HessianRadialFamily
