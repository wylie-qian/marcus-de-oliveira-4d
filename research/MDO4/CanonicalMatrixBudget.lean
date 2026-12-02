import MDO4.BlockGapRelabel
import MDO4.PrincipalBudget

/-! Bounds on genuine matrix costs for the canonical Holden exceptional ray. -/
namespace OMA.MDO4.CanonicalMatrixBudget

open scoped BigOperators Matrix Quaternion
open QuaternionCover (Vec Quat Mat coords spin orthogonalSpin)
open SpectralOrbit (Perm Unitary4 Orthogonal4)
open BlockGapCoordinates (expectation exceptional ordinaryCost)

noncomputable section

private def squaredNorm (q : Vec) : ℝ := q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2

private def coordinateProduct (q : Vec) : ℝ := q 0 * q 1 * q 2 * q 3

private def spinObstruction (q r : Vec) : ℝ :=
  2 * (coordinateProduct q + coordinateProduct r) - ∑ i, (q i)^2 * (r i)^2

private def spinPrincipal (q r : Vec) : ℝ :=
  (q 0^2 + q 1^2 + r 0^2 + r 1^2 - q 2^2 - q 3^2 - r 2^2 - r 3^2) / 2

private def spinSingleton (q r : Vec) : ℝ := q 0*r 0 + q 1*r 1 + q 2*r 2 + q 3*r 3

private def spinCrossed (q r : Vec) : ℝ := q 0*q 1 + r 0*r 1 - q 2*q 3 - r 2*r 3

private def spinAuxiliary (q r : Vec) : ℝ := -(q 0*r 1 + q 1*r 0 + q 2*r 3 + q 3*r 2)

private theorem spinObstruction_nonpos_of_principal_zero (q r : Vec)
    (hn : squaredNorm q = squaredNorm r) (ha : spinPrincipal q r = 0) : spinObstruction q r ≤ 0 := by
  let x : Vec := ![|q 0|, |q 2|, |q 1|, |q 3|]
  let y : Vec := ![|r 0|, |r 2|, |r 1|, |r 3|]
  have hxy : (∑ i, (x i)^2) = ∑ i, (y i)^2 := by
    simp [x, y, Fin.sum_univ_four]
    unfold squaredNorm at hn
    linarith only [hn]
  have h := SpectralOrbit.quaternion_scalar_bound x y (fun i => by fin_cases i <;> simp [x])
    (fun i => by fin_cases i <;> simp [y]) hxy
  have hzero : x 0 ^ 2 - y 1 ^ 2 + (x 2 ^ 2 - y 3 ^ 2) = 0 := by
    simp [x, y]
    unfold squaredNorm at hn
    unfold spinPrincipal at ha
    linarith only [hn, ha]
  have hq : coordinateProduct q ≤ coordinateProduct x := by
    have hb := le_abs_self (coordinateProduct q)
    simp only [coordinateProduct, abs_mul] at hb
    simp [coordinateProduct, x]
    linarith only [hb]
  have hr : coordinateProduct r ≤ coordinateProduct y := by
    have hb := le_abs_self (coordinateProduct r)
    simp only [coordinateProduct, abs_mul] at hb
    simp [coordinateProduct, y]
    linarith only [hb]
  have hpair : (∑ i, (x i)^2 * (y i)^2) = ∑ i, (q i)^2 * (r i)^2 := by
    simp [x, y, Fin.sum_univ_four]
    ring
  change spinObstruction x y ≤ _ at h
  rw [hzero, zero_mul, abs_zero] at h
  unfold spinObstruction at h ⊢
  rw [hpair] at h
  linarith only [h, hq, hr]

private abbrev Triple := Fin 3 → ℝ

private def lorentz (x y : Triple) : ℝ := x 0*y 0 - x 1*y 1 - x 2*y 2

private def nullTriple (x y : ℝ) : Triple := ![x^2+y^2, 2*x*y, x^2-y^2]

private theorem nullTriple_time_nonneg (x y : ℝ) : 0 ≤ nullTriple x y 0 := by
  change 0 ≤ x^2 + y^2
  positivity

private theorem nullTriple_null (x y : ℝ) : lorentz (nullTriple x y) (nullTriple x y) = 0 := by
  simp [lorentz, nullTriple]
  ring

private theorem lorentz_nonneg {x y : Triple} (hx : 0 ≤ x 0) (hy : 0 ≤ y 0)
    (hx' : 0 ≤ lorentz x x) (hy' : 0 ≤ lorentz y y) : 0 ≤ lorentz x y := by
  have hxs : x 1^2 + x 2^2 ≤ x 0^2 := by
    unfold lorentz at hx'
    nlinarith only [hx']
  have hys : y 1^2 + y 2^2 ≤ y 0^2 := by
    unfold lorentz at hy'
    nlinarith only [hy']
  have hbound : (x 1*y 1 + x 2*y 2)^2 ≤ (x 0*y 0)^2 := by
    have h := mul_le_mul hxs hys (by positivity : 0 ≤ y 1^2+y 2^2) (sq_nonneg (x 0))
    nlinarith only [h, sq_nonneg (x 1*y 2-x 2*y 1)]
  have hle := le_of_sq_le_sq hbound (mul_nonneg hx hy)
  unfold lorentz
  linarith only [hle]

private def bell (q r : Vec) : Fin 4 → Triple :=
  ![nullTriple (-q 0+q 1) (r 1-r 0), nullTriple (-q 0-q 1) (r 1+r 0),
    nullTriple (r 3+r 2) (q 2+q 3), nullTriple (r 3-r 2) (q 2-q 3)]

private def walsh (a b c d : ℝ) (v : Fin 4 → Triple) : Triple :=
  (1/4 : ℝ) • (a • v 0 + b • v 1 + c • v 2 + d • v 3)

private abbrev walshZero := walsh 1 1 1 1
private abbrev walshFirst := walsh 1 (-1) 1 (-1)
private abbrev walshSecond := walsh 1 1 (-1) (-1)
private abbrev walshBoth := walsh 1 (-1) (-1) 1

private theorem walsh_bounds (v : Fin 4 → Triple) (hf : ∀ i, 0 ≤ v i 0)
    (hn : ∀ i, lorentz (v i) (v i) = 0) (hpos : 0 < lorentz (walshBoth v) (walshBoth v)) :
    let D := lorentz (walshBoth v) (walshBoth v)
    D ≤ |lorentz (walshZero v) (walshBoth v)| ∧
      lorentz (walshSecond v) (walshSecond v) + D ≤ 0 ∧
      lorentz (walshZero v) (walshBoth v) = -lorentz (walshSecond v) (walshFirst v) := by
  dsimp only
  let M := walshBoth v
  let D := lorentz M M
  have hpos' : 0 < D := hpos
  have hflip : lorentz (-M) (-M) = D := by simp [lorentz, D]
  refine ⟨?_, ?_, ?_⟩
  · change D ≤ |lorentz (walshZero v) M|
    by_cases hM : 0 ≤ M 0
    · have hdiff : lorentz (walshZero v) M - D = (lorentz (v 1) M + lorentz (v 2) M)/2 := by
        simp only [lorentz, M, D, walsh, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      have hpair (i : Fin 4) := lorentz_nonneg (hf i) hM (hn i).ge hpos'.le
      exact (show D ≤ lorentz (walshZero v) M by linarith only [hdiff, hpair 1, hpair 2]).trans
        (le_abs_self _)
    · have hM' : 0 ≤ (-M) 0 := neg_nonneg.mpr (le_of_not_ge hM)
      have hdiff : -lorentz (walshZero v) M - D = (lorentz (v 0) (-M) + lorentz (v 3) (-M))/2 := by
        simp only [lorentz, M, D, walsh, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
        ring
      have hpair (i : Fin 4) := lorentz_nonneg (hf i) hM' (hn i).ge (hflip.ge.trans' hpos'.le)
      exact (show D ≤ -lorentz (walshZero v) M by linarith only [hdiff, hpair 0, hpair 3]).trans
        (neg_le_abs _)
  · have hid : lorentz (walshSecond v) (walshSecond v) + D =
        (lorentz (v 0) (v 0) + lorentz (v 1) (v 1) + lorentz (v 2) (v 2) + lorentz (v 3) (v 3) -
          2*lorentz (v 0) (v 2) - 2*lorentz (v 1) (v 3))/8 := by
      simp only [lorentz, M, D, walsh, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    have h₁ := lorentz_nonneg (hf 0) (hf 2) (hn 0).ge (hn 2).ge
    have h₂ := lorentz_nonneg (hf 1) (hf 3) (hn 1).ge (hn 3).ge
    change lorentz (walshSecond v) (walshSecond v) + D ≤ 0
    rw [hid, hn 0, hn 1, hn 2, hn 3]
    linarith only [h₁, h₂]
  · have hid : lorentz (walshZero v) M + lorentz (walshSecond v) (walshFirst v) =
        (lorentz (v 0) (v 0) - lorentz (v 1) (v 1) - lorentz (v 2) (v 2) + lorentz (v 3) (v 3))/8 := by
      simp only [lorentz, M, walsh, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hn 0, hn 1, hn 2, hn 3] at hid
    exact eq_neg_of_add_eq_zero_left (by simpa using hid)

private theorem bell_second (q r : Vec) : walshSecond (bell q r) =
    ![spinPrincipal q r, spinAuxiliary q r, (squaredNorm q - squaredNorm r)/2] := by
  funext i
  fin_cases i <;>
    simp [walsh, bell, nullTriple, spinPrincipal, spinAuxiliary, squaredNorm, smul_eq_mul] <;> ring

private theorem bell_first_time (q r : Vec) : walshFirst (bell q r) 0 = -spinCrossed q r := by
  simp [walsh, bell, nullTriple, spinCrossed, smul_eq_mul]
  ring

private theorem bell_first_space (q r : Vec) : walshFirst (bell q r) 1 = spinSingleton q r := by
  simp [walsh, bell, nullTriple, spinSingleton, smul_eq_mul]
  ring

private def discriminant (q r : Vec) : ℝ := 2*spinObstruction q r + (spinSingleton q r)^2

private theorem bell_both_square (q r : Vec) :
    lorentz (walshBoth (bell q r)) (walshBoth (bell q r)) = discriminant q r := by
  simp [lorentz, walsh, bell, nullTriple, discriminant, spinObstruction, spinSingleton,
    coordinateProduct, Fin.sum_univ_four, smul_eq_mul]
  ring

private def boost (k l : ℝ) (q r : Vec) : Vec :=
  ![k*q 0-l*r 1, k*q 1-l*r 0, k*q 2+l*r 3, k*q 3+l*r 2]

private theorem boost_norm (k l : ℝ) (q r : Vec) :
    squaredNorm (boost k l q r) - squaredNorm (boost k l r q) = (k^2-l^2)*(squaredNorm q-squaredNorm r) := by
  simp [boost, squaredNorm]
  ring

private theorem boost_principal (k l : ℝ) (q r : Vec) :
    spinPrincipal (boost k l q r) (boost k l r q) =
      (k^2+l^2)*spinPrincipal q r + 2*k*l*spinAuxiliary q r := by
  simp [boost, spinPrincipal, spinAuxiliary]
  ring

private theorem boost_singleton (k l : ℝ) (q r : Vec) :
    spinSingleton (boost k l q r) (boost k l r q) =
      (k^2+l^2)*spinSingleton q r - 2*k*l*spinCrossed q r := by
  simp [boost, spinSingleton, spinCrossed]
  ring

private theorem boost_discriminant (k l : ℝ) (q r : Vec) :
    discriminant (boost k l q r) (boost k l r q) = (k^2-l^2)^2*discriminant q r := by
  simp [discriminant, spinObstruction, spinSingleton, coordinateProduct, Fin.sum_univ_four, boost]
  ring

private theorem discriminant_estimate {h A B X D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hX : 0 ≤ X)
    (hh : A < h) (h₁ : D ≤ h*B + X) (h₂ : D*(h^2-A^2) ≤ (h*B + X)^2) :
    D ≤ B^2+2*A*B+2*X := by
  by_cases hJ : h*B+X ≤ B^2+2*A*B+2*X
  · exact h₁.trans hJ
  · have hJ' : X < B*(h-B-2*A) := by linarith only [lt_of_not_ge hJ]
    have hH : 0 < h-B-2*A := pos_of_mul_pos_right (hX.trans_lt hJ') hB
    have hab : 0 ≤ 2*h^2-A*B-2*A^2 := by
      have hBh : B ≤ h := by linarith only [hH, hA]
      have hAh : 2*A ≤ h := by linarith only [hH, hB]
      nlinarith only [mul_le_mul_of_nonneg_left hBh hA, mul_le_mul_of_nonneg_left hAh hA,
        mul_nonneg (hA.trans hh.le) (sub_nonneg.mpr hh.le)]
    have hx : 0 ≤ 2*h^2-2*A^2-2*B*h-X := by
      have hhB : 2*A ≤ h-B := by linarith only [hH]
      have h2h : A ≤ 2*h-B := by linarith only [hh, hH, hA]
      have hp := mul_le_mul h2h hhB (by positivity : 0 ≤ 2*A) (by linarith only [h2h, hA])
      nlinarith only [hp, hJ', mul_nonneg hA hB]
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr ((sq_lt_sq₀ hA (hA.trans hh.le)).2 hh))).mp
    have hprod : (h*B+X)^2 ≤ (B^2+2*A*B+2*X)*(h^2-A^2) := by
      nlinarith only [mul_nonneg (mul_nonneg hA hB) hab, mul_nonneg hX hx]
    exact h₂.trans hprod

private theorem spin_dcf (q r : Vec) (hn : squaredNorm q = squaredNorm r) :
    spinObstruction q r ≤ |spinPrincipal q r| * (|spinSingleton q r| + |spinCrossed q r|) := by
  let A := spinPrincipal q r
  let B := spinSingleton q r
  let F := spinCrossed q r
  let U := spinAuxiliary q r
  let D := discriminant q r
  have hd : D = 2*spinObstruction q r+B^2 := rfl
  change spinObstruction q r ≤ |A| * (|B| + |F|)
  by_cases hτ : spinObstruction q r ≤ 0
  · exact hτ.trans (by positivity)
  have hD : 0 < D := by linarith only [hd, sq_nonneg B, lt_of_not_ge hτ]
  have hb := bell_both_square q r
  have hnn (i : Fin 4) : 0 ≤ bell q r i 0 := by fin_cases i <;> exact nullTriple_time_nonneg _ _
  have hnz (i : Fin 4) : lorentz (bell q r i) (bell q r i) = 0 := by
    fin_cases i <;> exact nullTriple_null _ _
  obtain ⟨hmain, heta, hpair⟩ := walsh_bounds (bell q r) hnn hnz (hb ▸ hD)
  have h2 : walshSecond (bell q r) = ![A, U, 0] := by rw [bell_second, hn, sub_self, zero_div]
  rw [hb, h2] at heta
  have hD' : A^2-U^2+D ≤ 0 := by simpa [lorentz, pow_two] using heta
  have hsp : 0 < U^2-A^2 := by linarith only [hD', hD]
  have hAU : |A| < |U| := by
    apply (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    simpa only [sq_abs] using (sub_pos.mp hsp)
  rw [h2] at hpair
  have he : lorentz (walshZero (bell q r)) (walshBoth (bell q r)) = A*F + U*B := by
    rw [hpair]
    simp [lorentz, bell_first_time, bell_first_space, A, B, F, U]
    ring
  have hfirst : D ≤ |U| * |B| + |A| * |F| := by
    rw [hb, he] at hmain
    exact hmain.trans (by simpa [abs_mul, add_comm] using abs_add_le (A*F) (U*B))
  let s := if 0 ≤ U then Real.sqrt (U^2-A^2) else -(Real.sqrt (U^2-A^2))
  let k := U+s
  let l := -A
  have hs : s^2 = U^2-A^2 := by
    dsimp only [s]
    split <;> simp [Real.sq_sqrt hsp.le]
  have hk : k ≠ 0 := by
    have ht := Real.sqrt_pos.2 hsp
    dsimp only [k, s]
    split <;> rename_i hu <;> linarith only [ht, hu]
  have hsumSq : k^2+l^2 = 2*U*k := by
    dsimp only [k, l]
    linear_combination hs
  have hdiffSq : k^2-l^2 = 2*s*k := by
    dsimp only [k, l]
    linear_combination -hs
  let q' := boost k l q r
  let r' := boost k l r q
  have hn' : squaredNorm q' = squaredNorm r' := by
    apply sub_eq_zero.mp
    rw [boost_norm, hn, sub_self, mul_zero]
  have ha' : spinPrincipal q' r' = 0 := by
    rw [boost_principal, hsumSq]
    change (2*U*k)*A+2*k*(-A)*U = 0
    ring
  have hb' : spinSingleton q' r' = 2*k*(U*B+A*F) := by
    rw [boost_singleton, hsumSq]
    change (2*U*k)*B-2*k*(-A)*F = _
    ring
  have ht' := spinObstruction_nonpos_of_principal_zero q' r' hn' ha'
  have hsecond : D*(U^2-A^2) ≤ (U*B+A*F)^2 := by
    have htop : discriminant q' r' ≤ (spinSingleton q' r')^2 := by
      unfold discriminant
      linarith only [ht']
    rw [boost_discriminant, hdiffSq, hb'] at htop
    change (2*s*k)^2*D ≤ (2*k*(U*B+A*F))^2 at htop
    rw [show (2*s*k)^2 = (2*k)^2*s^2 by ring, hs] at htop
    apply (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hk))).mp
    nlinarith only [htop]
  have htri : |U*B+A*F| ≤ |U| * |B| + |A| * |F| := by
    simpa only [abs_mul] using abs_add_le (U*B) (A*F)
  have htriSq : (U*B+A*F)^2 ≤ (|U| * |B| + |A| * |F|)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 htri
  have hbounded := discriminant_estimate (abs_nonneg A) (abs_nonneg B)
    (mul_nonneg (abs_nonneg A) (abs_nonneg F)) hAU hfirst
    (by simpa only [sq_abs] using hsecond.trans htriSq)
  rw [sq_abs] at hbounded
  linarith only [hd, hbounded]

/-- Minus one half of the signed expectation of the canonical plus-sign ray. -/
def canonicalObstruction (w : Perm → ℝ) : ℝ := -expectation w exceptional / 2

/-- The obstruction uses only singleton and unordered pair masses. -/
theorem canonicalObstruction_eq_blocks (w : Perm → ℝ) :
    canonicalObstruction w =
      -((∑ i : Fin 4, blockMass w {i} {i}) + blockMass w {0,1} {0,2} +
        blockMass w {0,1} {1,3} - blockMass w {0,2} {0,1} - blockMass w {0,2} {2,3}) / 4 := by
  let b := BlockGapCoordinates.blockIndicator
  have h : (2 : ℝ) • exceptional =
      (∑ i : Fin 4, b {i} {i}) + b {0,1} {0,2} + b {0,1} {1,3} - b {0,2} {0,1} - b {0,2} {2,3} := by
    funext p
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_apply,
      exceptional, b, BlockGapCoordinates.blockIndicator]
    exact_mod_cast BlockGapCoordinates.exceptionalInt_eq_blocks p
  have he := congrArg (expectation w) h
  simp only [b, map_smul, map_sum, map_add, map_sub, smul_eq_mul,
    BlockGapCoordinates.expectation_blockIndicator] at he
  unfold canonicalObstruction
  linarith only [he]

private def minor (O : Mat) (i j a b : Fin 4) : ℝ := O i a * O j b - O i b * O j a

private theorem realPairMass (O : Orthogonal4) (i j a b : Fin 4) (hij : i ≠ j) (hab : a ≠ b) :
    blockMass (weight (complexOrthogonal O)) {i,j} {a,b} = (minor O.val i j a b)^2 := by
  have h := pairMarginal_eq_normSq (complexOrthogonal O) i j a b hij hab
  change _ = Complex.normSq ((O.val i a : ℂ) * (O.val j b : ℂ) - (O.val i b : ℂ) * (O.val j a : ℂ)) at h
  simpa only [blockMass, Finset.image_insert, Finset.image_singleton, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.normSq_ofReal, minor, pow_two] using h

private theorem realSingletonMass (O : Orthogonal4) (i a : Fin 4) :
    blockMass (weight (complexOrthogonal O)) {i} {a} = (O.val i a)^2 := by
  simp only [blockMass, Finset.image_singleton, Finset.singleton_inj]
  change rowMarginal (complexOrthogonal O) i a = _
  rw [rowMarginal_eq_normSq]
  change Complex.normSq (O.val i a : ℂ) = _
  simp only [Complex.normSq_ofReal, pow_two]

private def spinEntries (q r : Quat) : Mat :=
  let a := q.re
  let b := q.imI
  let c := q.imJ
  let d := q.imK
  let t := r.re
  let u := r.imI
  let v := r.imJ
  let w := r.imK
  ![![a*t+b*u+c*v+d*w, a*u-b*t-c*w+d*v, a*v+b*w-c*t-d*u, a*w-b*v+c*u-d*t],
    ![-a*u+b*t-c*w+d*v, a*t+b*u-c*v-d*w, -a*w+b*v+c*u-d*t, a*v+b*w+c*t+d*u],
    ![-a*v+b*w+c*t-d*u, a*w+b*v+c*u+d*t, a*t-b*u+c*v-d*w, -a*u-b*t+c*w+d*v],
    ![-a*w-b*v+c*u+d*t, -a*v+b*w-c*t+d*u, a*u+b*t+c*w+d*v, a*t-b*u-c*v+d*w]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 24000000 in
private theorem spin_eq_entries (q r : Quat) : spin q r false = spinEntries q r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [spin, QuaternionCover.twist, Bool.false_eq_true, if_false, coords, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;>
    simp (disch := decide) [QuaternionCover.basisVec, QuaternionCover.ofCoords, spinEntries,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> ring

private theorem squaredNorm_coords (q : Quat) : squaredNorm (coords q) = Quaternion.normSq q := by
  simp [squaredNorm, coords, Quaternion.normSq_def', pow_two]

private def crossSquares (O : Mat) : ℝ :=
  (minor O 0 1 0 2)^2 + (minor O 0 1 1 3)^2 -
    (minor O 0 2 0 1)^2 - (minor O 0 2 2 3)^2

private theorem spin_diag_sq (q r : Quat) : (∑ i, (spin q r false i i)^2) =
    4 * ∑ i, (coords q i)^2 * (coords r i)^2 := by
  simp [spin_eq_entries, spinEntries, coords, Fin.sum_univ_four]
  ring

set_option maxHeartbeats 22000000 in
private theorem spin_cross_sq (q r : Quat) : crossSquares (spin q r false) =
    -8 * ((Quaternion.normSq q)^2 * coordinateProduct (coords r) +
      (Quaternion.normSq r)^2 * coordinateProduct (coords q)) := by
  simp [spin_eq_entries, crossSquares, minor, spinEntries, coords, coordinateProduct, Quaternion.normSq_def']
  ring

private theorem spin_principal_eq (q r : Quat) (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1) :
    minor (spin q r false) 0 1 0 1 = spinPrincipal (coords q) (coords r) := by
  have h : minor (spin q r false) 0 1 0 1 =
      (q.re^2+q.imI^2)*Quaternion.normSq r+(r.re^2+r.imI^2)*Quaternion.normSq q-
        Quaternion.normSq q*Quaternion.normSq r := by
    simp [spin_eq_entries, spinEntries, minor, Quaternion.normSq_def']
    ring
  rw [h, hq, hr]
  rw [← squaredNorm_coords] at hq hr
  simp [spinPrincipal, coords]
  change q.re^2+q.imI^2+q.imJ^2+q.imK^2 = 1 at hq
  change r.re^2+r.imI^2+r.imJ^2+r.imK^2 = 1 at hr
  linarith only [hq, hr]

private theorem spin_crossed_eq (q r : Quat) (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1) :
    minor (spin q r false) 0 2 0 3 = -spinCrossed (coords q) (coords r) := by
  have h : minor (spin q r false) 0 2 0 3 =
      (-q.re*q.imI+q.imJ*q.imK)*Quaternion.normSq r +
      (-r.re*r.imI+r.imJ*r.imK)*Quaternion.normSq q := by
    simp [spin_eq_entries, spinEntries, minor, Quaternion.normSq_def']
    ring
  rw [h, hq, hr]
  simp [spinCrossed, coords]
  ring

private theorem spin_singleton_eq (q r : Quat) : spin q r false 0 0 = spinSingleton (coords q) (coords r) := by
  simp [spin_eq_entries, spinEntries, spinSingleton, coords]

private theorem exists_proper_spin_law (O : Orthogonal4) :
    ∃ (q r : Quat) (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1),
      weight (complexOrthogonal O) = weight (complexOrthogonal (orthogonalSpin q r false hq hr)) := by
  obtain ⟨q, r, b, hq, hr, hO⟩ := QuaternionCover.exists_spin_of_orthogonal O
  let V := complexOrthogonal (orthogonalSpin q r false hq hr)
  let d : Fin 4 → ℝ := if b then ![1,-1,-1,-1] else 1
  have hd (j : Fin 4) : Complex.normSq (d j : ℂ) = 1 := by
    cases b <;> fin_cases j <;> norm_num [d, Complex.normSq_ofReal]
  have hx : O.val = spin q r false * Matrix.diagonal d := by
    rw [hO]
    cases b
    · simp [d]
    · simpa [d] using QuaternionCover.spin_conj_eq_mul_diagonal q r
  have he (i j : Fin 4) : (complexOrthogonal O).val i j = 1 * V.val i j * (d j : ℂ) := by
    change (O.val i j : ℂ) = 1 * ((spin q r false i j : ℝ) : ℂ) * (d j : ℂ)
    rw [hx, Matrix.mul_diagonal]
    simp
  refine ⟨q, r, hq, hr, funext fun σ => ?_⟩
  exact weight_eq_of_phase_gauge V (complexOrthogonal O) (fun _ => 1) (fun j => (d j : ℂ))
    (fun _ => Complex.normSq_one) hd he σ

private theorem canonicalObstruction_spin (q r : Quat) (hq : Quaternion.normSq q = 1)
    (hr : Quaternion.normSq r = 1) :
    canonicalObstruction (weight (complexOrthogonal (orthogonalSpin q r false hq hr))) =
      spinObstruction (coords q) (coords r) := by
  let P := orthogonalSpin q r false hq hr
  change canonicalObstruction (weight (complexOrthogonal P)) = _
  rw [canonicalObstruction_eq_blocks]
  simp (disch := decide) only [realPairMass, realSingletonMass]
  change -((∑ i, (spin q r false i i)^2) + (minor (spin q r false) 0 1 0 2)^2 +
    (minor (spin q r false) 0 1 1 3)^2 - (minor (spin q r false) 0 2 0 1)^2 -
    (minor (spin q r false) 0 2 2 3)^2)/4 = _
  rw [show (∑ i, (spin q r false i i)^2) + (minor (spin q r false) 0 1 0 2)^2 +
      (minor (spin q r false) 0 1 1 3)^2 - (minor (spin q r false) 0 2 0 1)^2 -
      (minor (spin q r false) 0 2 2 3)^2 =
      (∑ i, (spin q r false i i)^2) + crossSquares (spin q r false) by unfold crossSquares; ring,
    spin_diag_sq, spin_cross_sq, hq, hr]
  unfold spinObstruction
  ring

/-- The canonical DCF bound on a real orthogonal matrix. The ordinary costs at
indices 0, 3 and 9 are respectively the principal block 12,12, the singleton 11
and the crossed block 13,14 in one-based notation. -/
theorem orthogonal_dcf (O : Orthogonal4) :
    let w := weight (complexOrthogonal O)
    canonicalObstruction w ≤ Real.sqrt (ordinaryCost w 0) *
      (Real.sqrt (ordinaryCost w 3) + Real.sqrt (ordinaryCost w 9)) := by
  dsimp only
  obtain ⟨q, r, hq, hr, hweight⟩ := exists_proper_spin_law O
  rw [hweight, canonicalObstruction_spin]
  let P := orthogonalSpin q r false hq hr
  change spinObstruction (coords q) (coords r) ≤
    Real.sqrt (blockMass (weight (complexOrthogonal P)) {0,1} {0,1}) *
      (Real.sqrt (blockMass (weight (complexOrthogonal P)) {0} {0}) +
        Real.sqrt (blockMass (weight (complexOrthogonal P)) {0,2} {0,3}))
  rw [realPairMass P 0 1 0 1 (by decide) (by decide), realSingletonMass,
    realPairMass P 0 2 0 3 (by decide) (by decide)]
  change _ ≤ Real.sqrt ((minor (spin q r false) 0 1 0 1)^2) *
    (Real.sqrt ((spin q r false 0 0)^2) + Real.sqrt ((minor (spin q r false) 0 2 0 3)^2))
  rw [spin_principal_eq q r hq hr, spin_singleton_eq, spin_crossed_eq q r hq hr]
  simp only [Real.sqrt_sq_eq_abs, abs_neg]
  exact spin_dcf (coords q) (coords r) (by rw [squaredNorm_coords, squaredNorm_coords, hq, hr])

/-- The canonical obstruction is affine in the unordered block law. -/
theorem canonicalObstruction_mix (w v z : Perm → ℝ) (a : ℝ)
    (hm : ∀ I J, blockMass w I J = a * blockMass v I J + (1-a) * blockMass z I J) :
    canonicalObstruction w = a * canonicalObstruction v + (1-a) * canonicalObstruction z := by
  simp only [canonicalObstruction_eq_blocks, hm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- A nonnegative weighted sum of geometric means is bounded by the geometric mean of the sums. -/
theorem sqrt_mul_mix (a b x y u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    a * (Real.sqrt x * Real.sqrt y) + b * (Real.sqrt u * Real.sqrt v) ≤
      Real.sqrt (a*x+b*u) * Real.sqrt (a*y+b*v) := by
  have hp : 0 ≤ a*x+b*u := by positivity
  have hq : 0 ≤ a*y+b*v := by positivity
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hq]
  let X := Real.sqrt x
  let Y := Real.sqrt y
  let U := Real.sqrt u
  let V := Real.sqrt v
  change (a*(X*Y)+b*(U*V))^2 ≤ (a*x+b*u)*(a*y+b*v)
  rw [← Real.sq_sqrt hx, ← Real.sq_sqrt hy, ← Real.sq_sqrt hu, ← Real.sq_sqrt hv]
  exact (by nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (X*V-U*Y))])

/-- The canonical DCF bound for genuine complex unitaries. -/
theorem unitary_dcf (U : Unitary4) :
    let w := weight U
    canonicalObstruction w ≤ Real.sqrt (ordinaryCost w 0) *
      (Real.sqrt (ordinaryCost w 3) + Real.sqrt (ordinaryCost w 9)) := by
  dsimp only
  obtain ⟨P, Q, a, ha, hm⟩ := exists_two_real_block_laws (n := Fin 4) (by decide) U
  let v := weight (complexOrthogonal P)
  let z := weight (complexOrthogonal Q)
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ha.2
  have hroot (i : Fin 13) :
      a * (Real.sqrt (ordinaryCost v 0) * Real.sqrt (ordinaryCost v i)) +
      (1-a) * (Real.sqrt (ordinaryCost z 0) * Real.sqrt (ordinaryCost z i)) ≤
      Real.sqrt (ordinaryCost (weight U) 0) * Real.sqrt (ordinaryCost (weight U) i) := by
    have hm' (j : Fin 13) : ordinaryCost (weight U) j = a * ordinaryCost v j + (1-a) * ordinaryCost z j :=
      hm _ _
    rw [hm' 0, hm' i]
    exact sqrt_mul_mix a (1-a) _ _ _ _ ha.1 hb
      (BlockGapCoordinates.ordinaryCost_nonneg (complexOrthogonal P) 0)
      (BlockGapCoordinates.ordinaryCost_nonneg (complexOrthogonal P) i)
      (BlockGapCoordinates.ordinaryCost_nonneg (complexOrthogonal Q) 0)
      (BlockGapCoordinates.ordinaryCost_nonneg (complexOrthogonal Q) i)
  have hv := mul_le_mul_of_nonneg_left (orthogonal_dcf P) ha.1
  have hz := mul_le_mul_of_nonneg_left (orthogonal_dcf Q) hb
  rw [canonicalObstruction_mix (weight U) v z a hm]
  change a*canonicalObstruction v+(1-a)*canonicalObstruction z ≤ _
  nlinarith only [hv, hz, hroot 3, hroot 9]

/-- The corresponding reciprocal inequality on the three ordinary coefficients. -/
theorem unitary_dcf_reciprocal (U : Unitary4) (a y f : ℝ) (ha : 0 ≤ a) (hy : 0 < y) (hf : 0 < f)
    (hcost : a*ordinaryCost (weight U) 0 + y*ordinaryCost (weight U) 3 + f*ordinaryCost (weight U) 9 <
      2*canonicalObstruction (weight U)) : a < 1/y+1/f := by
  have h0 := BlockGapCoordinates.ordinaryCost_nonneg U 0
  have h3 := BlockGapCoordinates.ordinaryCost_nonneg U 3
  have h9 := BlockGapCoordinates.ordinaryCost_nonneg U 9
  have hτ : 0 < canonicalObstruction (weight U) := by
    linarith only [hcost, mul_nonneg ha h0, mul_nonneg hy.le h3, mul_nonneg hf.le h9]
  have hroot := unitary_dcf U
  dsimp only at hroot
  have hA : 0 < Real.sqrt (ordinaryCost (weight U) 0) := by
    by_contra! hA
    have hz := le_antisymm hA (Real.sqrt_nonneg _)
    rw [hz, zero_mul] at hroot
    exact (not_lt_of_ge hroot) hτ
  exact SpectralOrbit.reciprocal_mixed_budget hτ hA (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    ha hy hf hroot (by simpa only [Real.sq_sqrt h0, Real.sq_sqrt h3, Real.sq_sqrt h9] using hcost)

private theorem blockMass_relabel (U : Unitary4) (row col : Perm) (I J : Finset (Fin 4)) :
    blockMass (weight (BlockGapRelabel.relabelUnitary row col U)) I J =
      blockMass (weight U) (I.image row) (J.image col) := by
  let e := BlockGapRelabel.relabelPerm row col
  have himage (σ : Perm) : (I.image row).image (e σ) = (I.image σ).image col := by
    rw [Finset.image_image, Finset.image_image]
    congr 1
    funext i
    simp [e, BlockGapRelabel.relabelPerm]
  have htest (σ : Perm) : (I.image row).image (e σ) = J.image col ↔ I.image σ = J := by
    rw [himage]
    exact (Finset.image_injective col.injective).eq_iff
  unfold blockMass
  rw [← Equiv.sum_comp e (fun σ => if (I.image row).image σ = J.image col then weight U σ else 0)]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [htest, BlockGapRelabel.weight_relabel]
  rfl

private def exchange : Perm := Equiv.swap (1 : Fin 4) 2

private theorem canonicalObstruction_eq_swapped (U : Unitary4) : canonicalObstruction (weight U) =
    SpectralOrbit.obstruction (weight (BlockGapRelabel.relabelUnitary exchange exchange U)) := by
  let V := BlockGapRelabel.relabelUnitary exchange exchange U
  let f : Fin 24 → ℝ := fun p => (SpectralOrbit.exceptional (RelaxedOrders.permutation p) : ℝ)
  let e := BlockGapRelabel.relabelIndex exchange exchange
  have he (p : Fin 24) : RelaxedOrders.permutation (e p) =
      exchange * RelaxedOrders.permutation p * exchange := by
    rw [show e = BlockGapRelabel.relabelIndex exchange exchange from rfl, BlockGapRelabel.permutation_relabelIndex]
    change exchange * RelaxedOrders.permutation p * exchange⁻¹ = _
    simp only [exchange, Equiv.swap_inv]
  have hf : f = exceptional ∘ e := by
    funext p
    have h := BlockGapCoordinates.exceptionalInt_eq_conjugate (e p)
    rw [he] at h
    have hswap : Equiv.swap (1 : Fin 4) 2 *
        (exchange * RelaxedOrders.permutation p * exchange) * Equiv.swap (1 : Fin 4) 2 =
      RelaxedOrders.permutation p := by
      ext j
      simp [exchange, Equiv.Perm.mul_apply]
    rw [hswap] at h
    change (SpectralOrbit.exceptional (RelaxedOrders.permutation p) : ℝ) =
      (BlockGapCoordinates.exceptionalInt (e p) : ℝ)
    exact_mod_cast h.symm
  have hs : expectation (weight V) f =
      ∑ σ : Perm, (SpectralOrbit.exceptional σ : ℝ) * weight V σ :=
    Equiv.sum_comp BlockGapRelabel.permutationEquiv
      (fun σ => (SpectralOrbit.exceptional σ : ℝ) * weight V σ)
  change canonicalObstruction (weight U) = SpectralOrbit.obstruction (weight V)
  rw [canonicalObstruction, SpectralOrbit.obstruction_eq_exceptional, ← hs, hf]
  rw [show V = BlockGapRelabel.relabelUnitary exchange exchange U from rfl,
    show e = BlockGapRelabel.relabelIndex exchange exchange from rfl, BlockGapRelabel.expectation_relabel]

/-- The principal block product, in the same plus-sign convention as the gap coordinates. -/
theorem unitary_principal_product (U : Unitary4) (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hτ : 0 ≤ canonicalObstruction (weight U)) :
    canonicalObstruction (weight U)^2 ≤ SpectralOrbit.principal (weight U) i *
      SpectralOrbit.principal (weight U) j := by
  let V := BlockGapRelabel.relabelUnitary exchange exchange U
  have hzero : exchange 0 = 0 := by decide
  have hne (k : Fin 4) (hk : k ≠ 0) : exchange k ≠ 0 :=
    fun h => hk (exchange.injective (h.trans hzero.symm))
  have hdist : exchange i ≠ exchange j := fun h => hij (exchange.injective h)
  have hinv (k : Fin 4) : exchange (exchange k) = k := by simp [exchange]
  have hprincipal (k : Fin 4) : SpectralOrbit.principal (weight V) (exchange k) =
      SpectralOrbit.principal (weight U) k := by
    change blockMass (weight V) {0, exchange k} {0, exchange k} = _
    rw [show V = BlockGapRelabel.relabelUnitary exchange exchange U from rfl, blockMass_relabel]
    simp only [SpectralOrbit.principal, Finset.image_insert, Finset.image_singleton, hzero, hinv]
  have h := SpectralOrbit.obstruction_le_principal_of_indices V (exchange i) (exchange j)
    (hne i hi) (hne j hj) hdist
  rw [hprincipal i, hprincipal j, ← canonicalObstruction_eq_swapped U] at h
  have hp := mul_nonneg (SpectralOrbit.principal_nonnegative U i hi) (SpectralOrbit.principal_nonnegative U j hj)
  exact ((sq_le_sq₀ hτ (Real.sqrt_nonneg _)).mpr h).trans_eq (Real.sq_sqrt hp)

/-- The same principal product expressed as two real principal minors. -/
theorem orthogonal_principal_product (O : Orthogonal4) (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0)
    (hij : i ≠ j) (hτ : 0 ≤ canonicalObstruction (weight (complexOrthogonal O))) :
    canonicalObstruction (weight (complexOrthogonal O))^2 ≤
      (O.val 0 0 * O.val i i - O.val 0 i * O.val i 0)^2 *
      (O.val 0 0 * O.val j j - O.val 0 j * O.val j 0)^2 := by
  simpa only [SpectralOrbit.principal, realPairMass O 0 i 0 i hi.symm hi.symm,
    realPairMass O 0 j 0 j hj.symm hj.symm, minor] using
    unitary_principal_product (complexOrthogonal O) i j hi hj hij hτ

private theorem spin_other_singleton_eq (q r : Quat) : spin q r false 1 1 =
    (coords q 0)*(coords r 0)+(coords q 1)*(coords r 1)-
      (coords q 2)*(coords r 2)-(coords q 3)*(coords r 3) := by
  simp [spin_eq_entries, spinEntries, coords]

private theorem spin_other_crossed_eq (q r : Quat) (hq : Quaternion.normSq q = 1)
    (hr : Quaternion.normSq r = 1) : minor (spin q r false) 0 2 1 2 =
    -((coords q 0)*(coords q 1)-(coords q 2)*(coords q 3)-
      ((coords r 0)*(coords r 1)-(coords r 2)*(coords r 3))) := by
  have h : minor (spin q r false) 0 2 1 2 =
      (-q.re*q.imI+q.imJ*q.imK)*Quaternion.normSq r +
      (r.re*r.imI-r.imJ*r.imK)*Quaternion.normSq q := by
    simp [spin_eq_entries, spinEntries, minor, Quaternion.normSq_def']
    ring
  rw [h, hq, hr]
  simp [coords]
  ring

/-- Unit spin coordinates for the canonical obstruction and the five ordinary
masses used by the singleton and crossed-minor inequalities. -/
theorem exists_orthogonal_spin_costs (O : Orthogonal4) :
    let w := weight (complexOrthogonal O)
    ∃ q r : Vec, (∑ i, (q i)^2) = 1 ∧ (∑ i, (r i)^2) = 1 ∧
      canonicalObstruction w = 2*(q 0*q 1*q 2*q 3+r 0*r 1*r 2*r 3) - ∑ i, (q i)^2*(r i)^2 ∧
      ordinaryCost w 0 = ((q 0)^2+(q 1)^2+(r 0)^2+(r 1)^2-1)^2 ∧
      ordinaryCost w 3 = (q 0*r 0+q 1*r 1+q 2*r 2+q 3*r 3)^2 ∧
      ordinaryCost w 4 = (q 0*r 0+q 1*r 1-q 2*r 2-q 3*r 3)^2 ∧
      ordinaryCost w 9 = (q 0*q 1+r 0*r 1-q 2*q 3-r 2*r 3)^2 ∧
      ordinaryCost w 10 = (q 0*q 1-q 2*q 3-(r 0*r 1-r 2*r 3))^2 := by
  dsimp only
  obtain ⟨q, r, hq, hr, hweight⟩ := exists_proper_spin_law O
  let P := orthogonalSpin q r false hq hr
  rw [show weight (complexOrthogonal O) = weight (complexOrthogonal P) from hweight]
  have hq' : (∑ i, (coords q i)^2) = 1 := by
    simpa [Fin.sum_univ_four, squaredNorm] using (squaredNorm_coords q).trans hq
  have hr' : (∑ i, (coords r i)^2) = 1 := by
    simpa [Fin.sum_univ_four, squaredNorm] using (squaredNorm_coords r).trans hr
  refine ⟨coords q, coords r, hq', hr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact canonicalObstruction_spin q r hq hr
  · change blockMass (weight (complexOrthogonal P)) {0,1} {0,1} = _
    rw [realPairMass P 0 1 0 1 (by decide) (by decide)]
    change (minor (spin q r false) 0 1 0 1)^2 = _
    rw [spin_principal_eq q r hq hr]
    congr 1
    rw [Fin.sum_univ_four] at hq' hr'
    unfold spinPrincipal
    linarith only [hq', hr']
  · change blockMass (weight (complexOrthogonal P)) {0} {0} = _
    rw [realSingletonMass]
    change (spin q r false 0 0)^2 = _
    simp only [spin_singleton_eq, spinSingleton]
  · change blockMass (weight (complexOrthogonal P)) {1} {1} = _
    rw [realSingletonMass]
    change (spin q r false 1 1)^2 = _
    rw [spin_other_singleton_eq]
  · change blockMass (weight (complexOrthogonal P)) {0,2} {0,3} = _
    rw [realPairMass P 0 2 0 3 (by decide) (by decide)]
    change (minor (spin q r false) 0 2 0 3)^2 = _
    simp only [spin_crossed_eq q r hq hr, neg_sq, spinCrossed]
  · change blockMass (weight (complexOrthogonal P)) {0,2} {1,2} = _
    rw [realPairMass P 0 2 1 2 (by decide) (by decide)]
    change (minor (spin q r false) 0 2 1 2)^2 = _
    rw [spin_other_crossed_eq q r hq hr, neg_sq]

private theorem spin_cff_crossed_eq (q r : Quat) (hq : Quaternion.normSq q = 1)
    (hr : Quaternion.normSq r = 1) : minor (spin q r false) 0 3 0 1 =
    -((coords q 0)*(coords q 2)-(coords q 1)*(coords q 3)+
      (coords r 0)*(coords r 2)-(coords r 1)*(coords r 3)) := by
  have h : minor (spin q r false) 0 3 0 1 =
      (-q.re*q.imJ+q.imI*q.imK)*Quaternion.normSq r +
      (-r.re*r.imJ+r.imI*r.imK)*Quaternion.normSq q := by
    simp [spin_eq_entries, spinEntries, minor, Quaternion.normSq_def']
    ring
  rw [h, hq, hr]
  simp [coords]
  ring

/-- Unit spin coordinates for the canonical CFF budget and its three costs. -/
theorem exists_orthogonal_cff_spin_costs (O : Orthogonal4) :
    let w := weight (complexOrthogonal O)
    ∃ q r : Vec, (∑ i, (q i)^2) = 1 ∧ (∑ i, (r i)^2) = 1 ∧
      canonicalObstruction w = 2*(q 0*q 1*q 2*q 3+r 0*r 1*r 2*r 3) - ∑ i, (q i)^2*(r i)^2 ∧
      ordinaryCost w 3 = (q 0*r 0+q 1*r 1+q 2*r 2+q 3*r 3)^2 ∧
      ordinaryCost w 9 = (q 0*q 1-q 2*q 3+r 0*r 1-r 2*r 3)^2 ∧
      ordinaryCost w 11 = (q 0*q 2-q 1*q 3+r 0*r 2-r 1*r 3)^2 := by
  dsimp only
  obtain ⟨q, r, hq, hr, hweight⟩ := exists_proper_spin_law O
  let P := orthogonalSpin q r false hq hr
  rw [show weight (complexOrthogonal O) = weight (complexOrthogonal P) from hweight]
  have hq' : (∑ i, (coords q i)^2) = 1 := by
    simpa [Fin.sum_univ_four, squaredNorm] using (squaredNorm_coords q).trans hq
  have hr' : (∑ i, (coords r i)^2) = 1 := by
    simpa [Fin.sum_univ_four, squaredNorm] using (squaredNorm_coords r).trans hr
  refine ⟨coords q, coords r, hq', hr', canonicalObstruction_spin q r hq hr, ?_, ?_, ?_⟩
  · change blockMass (weight (complexOrthogonal P)) {0} {0} = _
    rw [realSingletonMass]
    change (spin q r false 0 0)^2 = _
    simp only [spin_singleton_eq, spinSingleton]
  · change blockMass (weight (complexOrthogonal P)) {0,2} {0,3} = _
    rw [realPairMass P 0 2 0 3 (by decide) (by decide)]
    change (minor (spin q r false) 0 2 0 3)^2 = _
    rw [spin_crossed_eq q r hq hr, neg_sq]
    unfold spinCrossed
    ring
  · change blockMass (weight (complexOrthogonal P)) {0,3} {0,1} = _
    rw [realPairMass P 0 3 0 1 (by decide) (by decide)]
    change (minor (spin q r false) 0 3 0 1)^2 = _
    rw [spin_cff_crossed_eq q r hq hr, neg_sq]

end

end OMA.MDO4.CanonicalMatrixBudget
