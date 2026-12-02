import MDO4.Certificate
import MDO4.QuaternionCover
import MDO4.RealSupport
import MDO4.SpectralOrbitScalar

/-! A fixed Holden exceptional expectation is controlled by a product of
principal two-row block masses. This gives the support bound whenever the
spectral gap is a nonnegative combination of this exception and those two
principal block indicators with a specified relation on the coefficients. -/

namespace OMA.MDO4.SpectralOrbit

open scoped BigOperators Matrix Quaternion
open QuaternionCover (Quat Vec Mat coords spin)

abbrev Perm := Equiv.Perm (Fin 4)
abbrev Unitary4 := unitary (Matrix (Fin 4) (Fin 4) ℂ)
abbrev Orthogonal4 := Matrix.orthogonalGroup (Fin 4) ℝ

/-- The principal two-row block containing `0` and `i`. -/
noncomputable def principal (w : Perm → ℝ) (i : Fin 4) : ℝ := blockMass w {0,i} {0,i}

private noncomputable def diagMass (w : Perm → ℝ) : ℝ := ∑ i, blockMass w {i} {i}

private noncomputable def crossMass (w : Perm → ℝ) : ℝ :=
  blockMass w {0,1} {0,2} + blockMass w {0,1} {1,3} -
    blockMass w {0,2} {0,1} - blockMass w {0,2} {2,3}

/-- Minus one half of the expectation of Holden's exceptional gap at the identity. -/
noncomputable def obstruction (w : Perm → ℝ) : ℝ := (crossMass w - diagMass w) / 4

/-- Holden's exceptional gap with center `1234` and the minus sign. -/
def exceptional (σ : Perm) : ℤ :=
  match _root_.MDO4.Certificate.code σ with
  | 1234 => 2
  | 1243 | 1324 | 1423 | 1432 | 2134 | 2314 | 3214 | 3241 | 4132 | 4231 => 1
  | _ => 0

private def indicator (I J : Finset (Fin 4)) (σ : Perm) : ℤ := if I.image σ = J then 1 else 0

/-- The permutation indicator for the principal block containing `0` and `i`. -/
def principalIndicator (i : Fin 4) (σ : Perm) : ℤ := indicator {0,i} {0,i} σ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem exceptional_pointwise : ∀ σ : Perm, 2 * exceptional σ =
    (∑ i : Fin 4, indicator {i} {i} σ) - (indicator {0,1} {0,2} σ + indicator {0,1} {1,3} σ -
      indicator {0,2} {0,1} σ - indicator {0,2} {2,3} σ) := by decide

private theorem cast_indicator_sum (w : Perm → ℝ) (I J : Finset (Fin 4)) :
    (∑ σ : Perm, (indicator I J σ : ℝ) * w σ) = blockMass w I J := by
  simp [indicator, blockMass, apply_ite, ite_mul]

theorem obstruction_eq_exceptional (w : Perm → ℝ) :
    obstruction w = -(∑ σ : Perm, (exceptional σ : ℝ) * w σ)/2 := by
  have h (σ : Perm) : 2 * (exceptional σ : ℝ) =
      (∑ i : Fin 4, (indicator {i} {i} σ : ℝ)) -
      ((indicator {0,1} {0,2} σ : ℝ) + (indicator {0,1} {1,3} σ : ℝ) -
        (indicator {0,2} {0,1} σ : ℝ) - (indicator {0,2} {2,3} σ : ℝ)) := by
    exact_mod_cast exceptional_pointwise σ
  have hs := congrArg (fun f : Perm → ℝ => ∑ σ, f σ * w σ) (funext h)
  simp only [mul_assoc, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_mul] at hs
  rw [Finset.sum_comm] at hs
  simp only [cast_indicator_sum] at hs
  unfold obstruction crossMass diagMass
  linarith only [hs]

private def minor (A : Mat) (i j a b : Fin 4) : ℝ := A i a * A j b - A i b * A j a

private def diagSquare (A : Mat) : ℝ := ∑ i, (A i i)^2

private def crossSquare (A : Mat) : ℝ :=
  (minor A 0 1 0 2)^2 + (minor A 0 1 1 3)^2 - (minor A 0 2 0 1)^2 - (minor A 0 2 2 3)^2

private def coordProduct (q : Quat) : ℝ := q.re * q.imI * q.imJ * q.imK

private theorem principal_real (O : Orthogonal4) (i : Fin 4) (hi : i ≠ 0) :
    principal (weight (complexOrthogonal O)) i = (minor O.val 0 i 0 i)^2 := by
  have h := pairMarginal_eq_normSq (complexOrthogonal O) 0 i 0 i hi.symm hi.symm
  change _ = Complex.normSq ((O.val 0 0 : ℂ) * (O.val i i : ℂ) -
    (O.val 0 i : ℂ) * (O.val i 0 : ℂ)) at h
  simpa [principal, blockMass, Finset.image_insert, Finset.image_singleton, minor,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.normSq_apply, pow_two] using h

private theorem block_pair_real (O : Orthogonal4) (i j a b : Fin 4) (hij : i ≠ j) (hab : a ≠ b) :
    blockMass (weight (complexOrthogonal O)) {i,j} {a,b} = (minor O.val i j a b)^2 := by
  have h := pairMarginal_eq_normSq (complexOrthogonal O) i j a b hij hab
  change _ = Complex.normSq ((O.val i a : ℂ) * (O.val j b : ℂ) -
    (O.val i b : ℂ) * (O.val j a : ℂ)) at h
  simpa [blockMass, Finset.image_insert, Finset.image_singleton, minor,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.normSq_apply, pow_two] using h

private theorem diag_real (O : Orthogonal4) :
    diagMass (weight (complexOrthogonal O)) = diagSquare O.val := by
  unfold diagMass diagSquare
  apply Finset.sum_congr rfl
  intro i _
  simp only [blockMass, Finset.image_singleton, Finset.singleton_inj]
  change rowMarginal (complexOrthogonal O) i i = _
  rw [rowMarginal_eq_normSq]
  change Complex.normSq (O.val i i : ℂ) = _
  simp [Complex.normSq_apply, pow_two]

private theorem cross_real (O : Orthogonal4) :
    crossMass (weight (complexOrthogonal O)) = crossSquare O.val := by
  simp (disch := decide) only [crossMass, crossSquare, block_pair_real]

private def spinMatrix (q r : Quat) : Mat :=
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

private def columnSign (b : Bool) : Fin 4 → ℝ := if b then ![1,-1,-1,-1] else ![1,1,1,1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
private theorem spin_entry (q r : Quat) (b : Bool) (i j : Fin 4) :
    spin q r b i j = columnSign b j * spinMatrix q r i j := by
  have h₀ (v : Quat) : QuaternionCover.twist false v = v := by simp [QuaternionCover.twist]
  have h₁ (v : Quat) : QuaternionCover.twist true v = star v := by simp [QuaternionCover.twist]
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp only [spin, h₀, h₁, coords, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;>
    simp (disch := decide) [QuaternionCover.basisVec, QuaternionCover.ofCoords, spinMatrix,
      columnSign, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> ring

set_option maxRecDepth 16384 in
private theorem spin_diag (q r : Quat) (b : Bool) :
    diagSquare (spin q r b) = 4 * ∑ i, (coords q i)^2*(coords r i)^2 := by
  cases b <;>
    norm_num [diagSquare, spin_entry, coords, spinMatrix, columnSign, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
private theorem spin_cross (q r : Quat) (b : Bool) :
    crossSquare (spin q r b) = -8 *
      ((Quaternion.normSq q)^2 * coordProduct r + (Quaternion.normSq r)^2 * coordProduct q) := by
  cases b <;>
    norm_num [crossSquare, minor, spin_entry, spinMatrix, columnSign, coordProduct, Quaternion.normSq_def',
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> ring

private def pairCoord (q r : Quat) (i : Fin 4) : ℝ :=
  (coords q 0)^2 + (coords q i)^2 + (coords r 0)^2 + (coords r i)^2-1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
private theorem spin_principal (q r : Quat) (b : Bool) (i : Fin 4) (hi : i ≠ 0)
    (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1) :
    (minor (spin q r b) 0 i 0 i)^2 = (pairCoord q r i)^2 := by
  have h (k : Fin 4) (hk : k ≠ 0) : minor (spin q r b) 0 k 0 k = (if b then -1 else 1) *
      (((coords q 0)^2 + (coords q k)^2) * Quaternion.normSq r +
       ((coords r 0)^2 + (coords r k)^2) * Quaternion.normSq q -
       Quaternion.normSq q * Quaternion.normSq r) := by
    cases b <;> fin_cases k <;> first
    | exact False.elim (hk rfl)
    | (norm_num [minor, spin_entry, spinMatrix, columnSign, coords, Quaternion.normSq_def',
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring)
  rw [h i hi, hq, hr]
  cases b <;> simp [pairCoord] <;> ring

private theorem coord_sum_sq (q : Quat) : ∑ i, (coords q i)^2 = Quaternion.normSq q := by
  rw [Quaternion.normSq_def', Fin.sum_univ_four]
  simp [coords, pow_two]

private theorem scalar_pairCoord (q r : Quat) (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1) :
    -(2*(coordProduct q + coordProduct r)) - (∑ i, (coords q i)^2*(coords r i)^2) ≤
      |pairCoord q r 2 * pairCoord q r 3| := by
  let x (i : Fin 4) := |coords q i|
  let y (i : Fin 4) := |coords r i|
  have h := quaternion_scalar_bound x y (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) (by
    simp only [x, y, sq_abs, coord_sum_sq, hq, hr])
  have hn := (coord_sum_sq r).trans hr
  rw [Fin.sum_univ_four] at hn
  have h2 : (coords q 0)^2 - (coords r 1)^2 + ((coords q 2)^2 - (coords r 3)^2) =
      pairCoord q r 2 := by unfold pairCoord; linarith only [hn]
  have h3 : (coords q 0)^2 - (coords r 1)^2 + ((coords q 3)^2 - (coords r 2)^2) =
      pairCoord q r 3 := by unfold pairCoord; linarith only [hn]
  simp only [x, y, sq_abs, ← abs_mul, h2, h3] at h
  have hqabs := (le_abs_self (-(coordProduct q))).trans_eq (abs_neg _)
  have hrabs := (le_abs_self (-(coordProduct r))).trans_eq (abs_neg _)
  change 2 * (|coordProduct q| + |coordProduct r|) - _ ≤ _ at h
  linarith only [h, hqabs, hrabs]

private theorem coordProduct_eq_prod (q : Quat) : coordProduct q = ∏ i, coords q i := by
  simp [coordProduct, Fin.prod_univ_four, coords, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]

set_option maxRecDepth 8192 in
private theorem exists_index_permutation : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
    ∃ π : Perm, π 0 = 0 ∧ π 2 = i ∧ π 3 = j := by decide

private theorem scalar_pairCoord_at (q r : Quat) (hq : Quaternion.normSq q = 1)
    (hr : Quaternion.normSq r = 1) (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    -(2*(coordProduct q + coordProduct r)) - (∑ k, (coords q k)^2*(coords r k)^2) ≤
      |pairCoord q r i * pairCoord q r j| := by
  obtain ⟨π,h₀,h₂,h₃⟩ := exists_index_permutation i j hi hj hij
  let reindex (v : Quat) : Quat := QuaternionCover.ofCoords (coords v ∘ π)
  have he (v : Quat) (k : Fin 4) : coords (reindex v) k = coords v (π k) := by
    simp [reindex, QuaternionCover.coords_ofCoords]
  have hn (v : Quat) : Quaternion.normSq (reindex v) = Quaternion.normSq v := by
    rw [← coord_sum_sq (reindex v), ← coord_sum_sq v]
    simp only [he]
    exact Equiv.sum_comp π (fun k => (coords v k)^2)
  have hp (v : Quat) : coordProduct (reindex v) = coordProduct v := by
    simp only [coordProduct_eq_prod, he]
    exact Equiv.prod_comp π (coords v)
  have hs : (∑ k, (coords (reindex q) k)^2 * (coords (reindex r) k)^2) =
      ∑ k, (coords q k)^2 * (coords r k)^2 := by
    simp only [he]
    exact Equiv.sum_comp π (fun k => (coords q k)^2 * (coords r k)^2)
  have hpair (k : Fin 4) : pairCoord (reindex q) (reindex r) k = pairCoord q r (π k) := by
    simp only [pairCoord, he, h₀]
  have h := scalar_pairCoord (reindex q) (reindex r) ((hn q).trans hq) ((hn r).trans hr)
  simpa only [hp, hs, hpair, h₂, h₃] using h

/-- The fixed exceptional expectation bound using any two distinct principal blocks. -/
theorem obstruction_le_principal_real_of_indices (O : Orthogonal4) (i j : Fin 4)
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    obstruction (weight (complexOrthogonal O)) ≤ Real.sqrt
      (principal (weight (complexOrthogonal O)) i * principal (weight (complexOrthogonal O)) j) := by
  obtain ⟨q,r,b,hq,hr,hO⟩ := QuaternionCover.exists_spin_of_orthogonal O
  rw [obstruction, cross_real, diag_real, principal_real O i hi, principal_real O j hj,
    hO, spin_cross, spin_diag, spin_principal q r b i hi hq hr, spin_principal q r b j hj hq hr,
    ← mul_pow, Real.sqrt_sq_eq_abs, hq, hr]
  norm_num
  have h := scalar_pairCoord_at q r hq hr i j hi hj hij
  rw [abs_mul] at h
  linarith only [h]

/-- The fixed exceptional expectation bound for all real orthogonal matrices. -/
theorem obstruction_le_principal_real (O : Orthogonal4) :
    obstruction (weight (complexOrthogonal O)) ≤ Real.sqrt
      (principal (weight (complexOrthogonal O)) 2 * principal (weight (complexOrthogonal O)) 3) :=
  obstruction_le_principal_real_of_indices O 2 3 (by decide) (by decide) (by decide)

private theorem obstruction_mix {w v₁ v₂ : Perm → ℝ} {a : ℝ}
    (h : ∀ I J, blockMass w I J = a * blockMass v₁ I J + (1-a)*blockMass v₂ I J) :
    obstruction w = a * obstruction v₁ + (1-a) * obstruction v₂ := by
  simp only [obstruction, crossMass, diagMass, h, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem principal_nonnegative (U : Unitary4) (i : Fin 4) (hi : i ≠ 0) :
    0 ≤ principal (weight U) i := by
  simpa only [principal, blockMass, Finset.image_insert, Finset.image_singleton,
    pairMarginal_eq_normSq U 0 i 0 i hi.symm hi.symm] using
    Complex.normSq_nonneg (U.val 0 0 * U.val i i - U.val 0 i * U.val i 0)

private theorem sqrt_mul_mixture (a b x y u v : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    a * Real.sqrt (x*y) + b * Real.sqrt (u*v) ≤ Real.sqrt ((a*x+b*u)*(a*y+b*v)) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).1
  rw [Real.sq_sqrt (by positivity : 0 ≤ (a*x+b*u)*(a*y+b*v)), Real.sqrt_mul hx, Real.sqrt_mul hu]
  let X := Real.sqrt x
  let Y := Real.sqrt y
  let U := Real.sqrt u
  let V := Real.sqrt v
  have hx' : X^2=x := Real.sq_sqrt hx
  have hy' : Y^2=y := Real.sq_sqrt hy
  have hu' : U^2=u := Real.sq_sqrt hu
  have hv' : V^2=v := Real.sq_sqrt hv
  change (a*(X*Y)+b*(U*V))^2 ≤ (a*x+b*u)*(a*y+b*v)
  rw [← hx', ← hy', ← hu', ← hv']
  nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (X*V-U*Y))]

/-- The fixed exceptional expectation bound for complex unitaries and any two distinct principal blocks. -/
theorem obstruction_le_principal_of_indices (U : Unitary4) (i j : Fin 4)
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    obstruction (weight U) ≤ Real.sqrt (principal (weight U) i * principal (weight U) j) := by
  obtain ⟨O₁,O₂,a,ha,hmix⟩ := exists_two_real_block_laws (n := Fin 4) (by decide) U
  let V₁ := complexOrthogonal O₁
  let V₂ := complexOrthogonal O₂
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ha.2
  have hP (i : Fin 4) : principal (weight U) i =
      a * principal (weight V₁) i + (1-a) * principal (weight V₂) i := hmix _ _
  rw [obstruction_mix hmix, hP i, hP j]
  exact (add_le_add (mul_le_mul_of_nonneg_left
    (obstruction_le_principal_real_of_indices O₁ i j hi hj hij) ha.1)
    (mul_le_mul_of_nonneg_left (obstruction_le_principal_real_of_indices O₂ i j hi hj hij) hb)).trans
    (sqrt_mul_mixture a (1-a) _ _ _ _ ha.1 hb
      (principal_nonnegative V₁ i hi) (principal_nonnegative V₁ j hj)
      (principal_nonnegative V₂ i hi) (principal_nonnegative V₂ j hj))

/-- The product bound for the two principal blocks of the eleven-contact gap. -/
theorem obstruction_le_principal (U : Unitary4) :
    obstruction (weight U) ≤ Real.sqrt (principal (weight U) 2 * principal (weight U) 3) :=
  obstruction_le_principal_of_indices U 2 3 (by decide) (by decide) (by decide)

/-- The three-generator gap is nonnegative when the principal coefficients
have product at least the square of the exceptional coefficient. -/
theorem principal_combination_nonnegative (U : Unitary4) (μ ν ξ : ℝ)
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hξ : 0 ≤ ξ) (hprod : μ^2 ≤ ν*ξ) :
    0 ≤ -2*μ*obstruction (weight U) + ν*principal (weight U) 2 + ξ*principal (weight U) 3 := by
  let A := principal (weight U) 2
  let B := principal (weight U) 3
  have hA : 0 ≤ A := principal_nonnegative U 2 (by decide)
  have hB : 0 ≤ B := principal_nonnegative U 3 (by decide)
  have hprod' : Real.sqrt (ν*A) * Real.sqrt (ξ*B) = Real.sqrt (ν*ξ) * Real.sqrt (A*B) := by
    rw [Real.sqrt_mul hν A, Real.sqrt_mul hξ B, Real.sqrt_mul hν ξ, Real.sqrt_mul hA B]
    ring
  have hsum : 2 * (Real.sqrt (ν*ξ) * Real.sqrt (A*B)) ≤ ν*A+ξ*B := by
    nlinarith only [sq_nonneg (Real.sqrt (ν*A)-Real.sqrt (ξ*B)), hprod',
      Real.sq_sqrt (mul_nonneg hν hA), Real.sq_sqrt (mul_nonneg hξ hB)]
  have hνξ : μ ≤ Real.sqrt (ν*ξ) := by
    apply (sq_le_sq₀ hμ (Real.sqrt_nonneg _)).1
    simpa only [Real.sq_sqrt (mul_nonneg hν hξ)] using hprod
  have hc := mul_le_mul_of_nonneg_right hνξ (Real.sqrt_nonneg (A*B))
  have hτ := mul_le_mul_of_nonneg_left (obstruction_le_principal U) hμ
  change 0 ≤ -2*μ*obstruction (weight U) + ν*A + ξ*B
  change μ*obstruction (weight U) ≤ μ*Real.sqrt (A*B) at hτ
  linarith only [hsum, hc, hτ]

/-- Every gap of the displayed three-generator form passes the support test. -/
theorem gap_nonnegative (U : Unitary4) (g : Perm → ℝ) (μ ν ξ : ℝ)
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hξ : 0 ≤ ξ) (hprod : μ^2 ≤ ν*ξ)
    (hgap : ∀ σ, g σ = μ*(exceptional σ : ℝ) + ν*(principalIndicator 2 σ : ℝ) +
      ξ*(principalIndicator 3 σ : ℝ)) : 0 ≤ ∑ σ, weight U σ * g σ := by
  let w := weight U
  have hex : (∑ σ : Perm, (exceptional σ : ℝ) * w σ) = -2 * obstruction w := by
    rw [obstruction_eq_exceptional]
    ring
  have hsum : (∑ σ : Perm, w σ * g σ) =
      -2*μ*obstruction w + ν*principal w 2 + ξ*principal w 3 := by
    calc
      (∑ σ : Perm, w σ * g σ) = ∑ σ : Perm, g σ * w σ :=
        Finset.sum_congr rfl (fun σ _ => mul_comm _ _)
      _ = _ := by
        simp only [hgap, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
          principalIndicator, cast_indicator_sum, principal, hex]
        ring
  rw [hsum]
  exact principal_combination_nonnegative U μ ν ξ hμ hν hξ hprod

end OMA.MDO4.SpectralOrbit
