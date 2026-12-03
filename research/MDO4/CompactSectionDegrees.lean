import MDO4.EliminantAxisDegree
import MDO4.SpectralTangent
import MDO4.SpectralCoefficientBound

/-! Degree four in principal and crossed matching directions. -/

/- Determinant degree bounds from one row with lower degree caps. -/

namespace OMA.MDO4.CompactSectionDegreeCore

open Matrix Polynomial
open scoped BigOperators Polynomial

private abbrev Mat (R : Type*) := Matrix (Fin 14) (Fin 14) R
private def last : Fin 14 := 13
private def cap (j : Fin 14) : ℕ := if j.val < 4 ∨ j = last then 2 else 1

private theorem cap_sum : (∑ j : Fin 14, cap j) = 19 := by decide +kernel

/-- A supported last row costs one degree in every nonzero determinant term. -/
theorem det_degree_le {R : Type*} [CommRing R] (A : Mat R[X])
    (hentry : ∀ i j, (A i j).natDegree ≤ (if j.val < 4 ∨ j = last then 2 else 1))
    (hlast : ∀ j, (j.val < 4 ∨ j = last) → (A last j).natDegree ≤ 1)
    (hzero : ∀ j, ¬(j.val < 4 ∨ j = last) → A last j = 0) :
    A.det.natDegree ≤ 18 := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have hprod : (∏ j : Fin 14, A (σ j) j).natDegree ≤ 18 := by
    let b : Fin 14 := σ.symm last
    have hb : σ b = last := σ.apply_symm_apply last
    have he : b ∈ (Finset.univ : Finset (Fin 14)) := Finset.mem_univ b
    rw [← Finset.prod_erase_mul _ _ he, hb]
    by_cases hs : b.val < 4 ∨ b = last
    · apply Polynomial.natDegree_mul_le.trans
      have hr := (Polynomial.natDegree_prod_le (Finset.univ.erase b) (fun j => A (σ j) j)).trans
        (Finset.sum_le_sum (fun j _ => hentry (σ j) j))
      change (∏ j ∈ Finset.univ.erase b, A (σ j) j).natDegree ≤ ∑ j ∈ Finset.univ.erase b, cap j at hr
      have ht := Finset.sum_erase_add (Finset.univ : Finset (Fin 14)) cap he
      rw [cap_sum, show cap b = 2 from if_pos hs] at ht
      have hu := hlast b hs
      omega
    · rw [hzero b hs, mul_zero]
      simp
  obtain e | e := Int.units_eq_one_or (Equiv.Perm.sign σ)
  · simpa [e] using hprod
  · simpa [e] using hprod

end OMA.MDO4.CompactSectionDegreeCore

/- Clearing the Hessian height in the polynomial coefficient ring. -/

namespace OMA.MDO4.CompactSectionRingOps

open Polynomial SpectralMatching SpectralCubic SpectralEliminant
open scoped Matrix Polynomial

set_option autoImplicit false
set_option maxRecDepth 6400

private abbrev Vec (A : Type*) := Fin 14 → A

private def rMul {A : Type*} [CommRing A] : A → A → A := (·*·)
private def rPow {A : Type*} [CommRing A] : A → ℕ → A := (·^·)
private def rNat {A : Type*} [CommRing A] : ℕ → A := Nat.cast
private def rSub {A : Type*} [CommRing A] : Vec A → Vec A → Vec A := (·-·)
private def rSmul {A : Type*} [CommRing A] : A → Vec A → Vec A := (· • ·)
private def rOne {A : Type*} [CommRing A] : Vec A := ones

private theorem wrapped_eq {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (g : Vec A) :
    rMul (rNat 27) (hessian (rSub (rSmul (cubic g) rOne)
      (rSmul (rMul (rNat 3) (quadratic g)) g))).det =
    rMul (rMul (rPow (rNat 3) 14) (rPow (quadratic g) 12)) (eliminant g) :=
  SpectralTangent.cleared_determinant_eq_eliminant g

section

variable {R : Type*} [CommRing R]

private theorem mul_eq (p q : R[X]) : rMul p q = p*q := by
  rfl

private theorem pow_eq (p : R[X]) (n : ℕ) : rPow p n = p^n := by
  rfl

private theorem nat_eq (n : ℕ) : rNat (A := R[X]) n = (n : R[X]) := by
  rfl

private theorem sub_eq (p q : Vec R[X]) : rSub p q = p-q := by
  rfl

private theorem smul_eq (p : R[X]) (q : Vec R[X]) : rSmul p q = p • q := by
  rfl

private theorem ones_eq : rOne (A := R[X]) = ones := by
  rfl

variable [IsDomain R] [CharZero R]

/-- Scalar projections are fixed at the polynomial coefficient type before taking a determinant. -/
noncomputable def center (g : Vec R[X]) : Vec R[X] :=
  cubic g • (ones : Vec R[X]) - ((3:R[X])*quadratic g) • g

omit [IsDomain R] [CharZero R] in
private theorem center_eq (g : Vec R[X]) :
    rSub (rSmul (cubic g) rOne) (rSmul (rMul (rNat 3) (quadratic g)) g) = center g := by
  simp only [mul_eq,nat_eq,sub_eq,smul_eq,ones_eq,Nat.cast_ofNat,center]

omit [IsDomain R] [CharZero R] in
private theorem lead_eq (p : R[X]) : rMul (rNat 27) p = 27*p := by
  simp only [mul_eq,nat_eq,Nat.cast_ofNat]

omit [IsDomain R] [CharZero R] in
private theorem tail_eq (k q : R[X]) :
    rMul (rMul (rPow (rNat 3) 14) (rPow k 12)) q = (3:R[X])^14*k^12*q := by
  simp only [mul_eq,pow_eq,nat_eq,Nat.cast_ofNat]

private noncomputable def rawCenter (g : Vec R[X]) : Vec R[X] :=
  rSub (rSmul (cubic g) rOne) (rSmul (rMul (rNat 3) (quadratic g)) g)

noncomputable def cleared (g : Vec R[X]) := hessian (rawCenter g)

omit [IsDomain R] [CharZero R] in
theorem cleared_eq (g : Vec R[X]) : cleared g = hessian (center g) :=
  congrArg hessian (center_eq g)

private def ClearedIdentity (k p q : R[X]) : Prop :=
  rMul (rNat 27) p = rMul (rMul (rPow (rNat 3) 14) (rPow k 12)) q

private theorem polynomial_eq (g : Vec R[X]) :
    ClearedIdentity (quadratic g) (cleared g).det (eliminant g) :=
  wrapped_eq g

private theorem degree_le_of_cleared (K p q : R[X]) (d : ℕ) (hK : K ≠ 0)
    (hd : p.natDegree ≤ d) (identity : ClearedIdentity K p q) : q.natDegree ≤ d := by
  unfold ClearedIdentity at identity
  have heq := (lead_eq p).symm.trans (identity.trans (tail_eq K q))
  by_cases hq : q = 0
  · simp [hq]
  have h3 : (3 : R[X]) ≠ 0 := by norm_num
  have hn : (3 : R[X])^14*K^12 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 14 h3) (pow_ne_zero 12 hK)
  have hb := Polynomial.natDegree_mul_le_of_le (by norm_num : (27 : R[X]).natDegree ≤ 0) hd
  rw [heq, Polynomial.natDegree_mul hn hq] at hb
  omega

/-- A bounded cleared determinant bounds the eliminant when the height quadratic is nonzero. -/
theorem degree_le_cleared (g : Vec R[X]) (d : ℕ) (hK : quadratic g ≠ 0)
    (hd : (cleared g).det.natDegree ≤ d) : (eliminant g).natDegree ≤ d :=
  degree_le_of_cleared _ _ _ d hK hd (polynomial_eq g)

private theorem quartic_of_cleared (K p q : R[X]) (hK : K.natDegree = 1)
    (hbound : ((X : R[X])*((3 : R[X])*K)*p).natDegree ≤ 18)
    (identity : ClearedIdentity K p q) : q.natDegree ≤ 4 := by
  unfold ClearedIdentity at identity
  have heq := (lead_eq p).symm.trans (identity.trans (tail_eq K q))
  by_cases hq : q = 0
  · simp [hq]
  have hnK : K ≠ 0 := by
    intro h
    rw [h,Polynomial.natDegree_zero] at hK
    exact Nat.zero_ne_one hK
  have h3 : (3 : R[X]) ≠ 0 := by norm_num
  have hn : (3 : R[X])^14*K^12 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 14 h3) (pow_ne_zero 12 hnK)
  have hp : p ≠ 0 := by
    intro h
    apply mul_ne_zero hn hq
    rw [← heq,h,mul_zero]
  have ht : X*(3*K) ≠ 0 := mul_ne_zero Polynomial.X_ne_zero (mul_ne_zero h3 hnK)
  have hdeg : (X*(3*K)).natDegree = 2 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (mul_ne_zero h3 hnK),
      Polynomial.natDegree_mul h3 hnK,Polynomial.natDegree_X,Polynomial.natDegree_ofNat,hK]
  have hcap : p.natDegree ≤ 16 := by
    have hb := hbound
    rw [Polynomial.natDegree_mul ht hp,hdeg] at hb
    omega
  have hd := Polynomial.natDegree_mul_le_of_le (by norm_num : (27 : R[X]).natDegree ≤ 0) hcap
  rw [heq,Polynomial.natDegree_mul hn hq,
    Polynomial.natDegree_mul (pow_ne_zero 14 h3) (pow_ne_zero 12 hnK),
    Polynomial.natDegree_pow,Polynomial.natDegree_pow,Polynomial.natDegree_ofNat,hK] at hd
  omega

/-- A degree bound for the cleared determinant gives the corresponding eliminant bound. -/
theorem degree_from_cleared (g : Vec R[X]) (hK : (quadratic g).natDegree = 1)
    (hbound : ((X : R[X])*(3*quadratic g)*(cleared g).det).natDegree ≤ 18) :
    (eliminant g).natDegree ≤ 4 :=
  quartic_of_cleared (quadratic g) (cleared g).det (eliminant g) hK hbound (polynomial_eq g)

end

end OMA.MDO4.CompactSectionRingOps

/- The nonsingleton degree bound from the supported endpoint column operation. -/

namespace OMA.MDO4.CompactSectionDegreeAlgebra

open Matrix Polynomial SpectralCubic SpectralMatching SpectralEliminant EliminantAxisDegree
open scoped BigOperators Polynomial Matrix

set_option maxHeartbeats 10000000
set_option maxRecDepth 6500
set_option Elab.async false

private abbrev Mat (R : Type*) := Matrix (Fin 14) (Fin 14) R
private abbrev Vec (R : Type*) := Fin 14 → R
private def last : Fin 14 := 13

private theorem C_ones {R : Type*} [CommRing R] :
    (C : R →+* R[X]) ∘ (ones : Vec R) = ones := by
  funext j
  simp [ones]

private theorem C_direction {R : Type*} [CommRing R] (a : Fin 13) :
    (C : R →+* R[X]) ∘ (direction a : Vec R) = direction a := by
  funext j
  simp [direction]

theorem height_coefficients {R : Type*} [CommRing R] (g : Vec R) (a : Fin 13) :
    let u : Vec R := direction a
    quadratic (alongAxis g a) = C (quadratic g) + X * C (2*polar g ones u) ∧
      cubic (alongAxis g a) = C (cubic g) + 3 * X * C (polar g u g) := by
  let v := (C : R →+* R[X]) ∘ g
  let u := (C : R →+* R[X]) ∘ direction a
  have hu : hessian u *ᵥ u = 0 := by
    dsimp only [u]
    rw [C_direction,hessian_direction_mul_direction]
  have hp : polar u v u = 0 := by
    rw [polar_exchange_last,polar_exchange_outer]
    simp [polar,hu]
  have hc : cubic u = 0 := by simp [cubic,polar,hu]
  have hq : polar u ones u = 0 := by
    change quadratic ((C : R →+* R[X]) ∘ direction a) = 0
    rw [C_direction,quadratic_direction]
  refine ⟨?_,?_⟩
  · change quadratic (v+(X : R[X]) • u) = _
    have hv : quadratic (v+(X : R[X]) • u) =
        polar v ones v + X*(polar v ones u+polar u ones v) := by
      simp only [quadratic,polar,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,
        smul_dotProduct,dotProduct_smul,smul_eq_mul] at hq ⊢
      rw [hq]
      ring
    rw [hv,polar_exchange_outer u ones v]
    simp only [v,u,← C_ones,← map_polar, map_mul, map_ofNat, quadratic]
    ring
  · change cubic (v+(X : R[X]) • u) = _
    rw [cubic_add_smul,hp,hc,mul_zero,add_zero,mul_zero,add_zero]
    change polar v v v+3*X*polar v u v = _
    simp only [v,u,← map_polar,cubic]

private theorem vec_degree {R : Type*} [CommRing R] {d e : ℕ}
    (A : Mat R[X]) (w : Vec R[X]) (hA : ∀ i j, (A i j).natDegree ≤ d)
    (hw : ∀ i, (w i).natDegree ≤ e) (i : Fin 14) :
    ((A *ᵥ w) i).natDegree ≤ d+e := by
  change (∑ j : Fin 14, A i j*w j).natDegree ≤ d+e
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  exact Polynomial.natDegree_mul_le_of_le (hA i j) (hw j)

private def determinantMul {R : Type*} [CommRing R] (x y : R) : R := x*y

private theorem polynomial_determinantMul {R : Type*} [CommRing R] (x y : R[X]) :
    determinantMul x y = x*y := rfl

private theorem det_update_weight {R : Type*} [CommRing R]
    (A : Mat R) (w : Vec R) :
    (A.updateCol last (A *ᵥ w)).det = determinantMul (w last) A.det := by
  have hw (i : Fin 14) : ∑ j : Fin 14, w j • A i j = (A *ᵥ w) i := by
    simp only [smul_eq_mul, Matrix.mulVec, dotProduct, mul_comm]
  rw [← funext hw, Matrix.det_updateCol_sum, smul_eq_mul,determinantMul]

private theorem scaled_det_update {R : Type*} [CommRing R] (A : Mat R) (w : Vec R)
    (t p : R) (hw : w last = t) (hd : A.det = p) :
    (A.updateCol last (A *ᵥ w)).det = determinantMul t p :=
  (det_update_weight A w).trans (congrArg₂ determinantMul hw hd)

private theorem scaled_degree_bound {R : Type*} [CommRing R] (A : Mat R[X]) (w : Vec R[X])
    (t p : R[X]) (hw : w last = t) (hd : A.det = p)
    (h : (A.updateCol last (A *ᵥ w)).det.natDegree ≤ 18) :
    (t*p).natDegree ≤ 18 := by
  have he := (scaled_det_update A w t p hw hd).trans (polynomial_determinantMul t p)
  exact (congrArg Polynomial.natDegree he) ▸ h

private theorem degree_update {R : Type*} [CommRing R] (A : Mat R[X]) (col : Vec R[X])
    (hregular : ∀ i j, ¬ j.val < 4 → (A i j).natDegree ≤ 1)
    (hentry : ∀ i j, (A i j).natDegree ≤ 2)
    (hcolumn : ∀ i, (col i).natDegree ≤ 2)
    (hlast : ∀ j, (A last j).natDegree ≤ 1)
    (hcorner : (col last).natDegree ≤ 1)
    (hzero : ∀ j, 4 ≤ j.val → A last j = 0) :
    (A.updateCol last col).det.natDegree ≤ 18 := by
  apply CompactSectionDegreeCore.det_degree_le
  · intro i j
    change ((A.updateCol last col) i j).natDegree ≤ if j.val < 4 ∨ j = last then 2 else 1
    by_cases hj : j = last
    · subst j
      simpa only [Matrix.updateCol_apply,if_pos rfl,or_true,if_true] using hcolumn i
    by_cases hs : j.val < 4
    · simpa only [Matrix.updateCol_apply,if_neg hj,if_pos (Or.inl hs)] using hentry i j
    · simpa only [Matrix.updateCol_apply,if_neg hj,if_neg (not_or.mpr ⟨hs,hj⟩)] using hregular i j hs
  · intro j _
    change ((A.updateCol last col) last j).natDegree ≤ 1
    by_cases hj : j = last
    · subst j
      simpa only [Matrix.updateCol_apply,if_pos rfl,if_true] using hcorner
    · simpa only [Matrix.updateCol_apply,if_neg hj] using hlast j
  · intro j hj
    change ¬(j.val < 4 ∨ j = last) at hj
    change (A.updateCol last col) last j = 0
    have hg : ¬ j.val < 4 ∧ j ≠ last := not_or.mp hj
    simpa only [Matrix.updateCol_apply,if_neg hg.2] using hzero j (Nat.le_of_not_gt hg.1)

private theorem centre_mulvec {R : Type*} [CommRing R] (S u : Vec R) (t w : R)
    (hu : hessian u *ᵥ u = 0) :
    (hessian S-t • hessian u) *ᵥ (S+(t-w) • u) = hessian S *ᵥ (S-w • u) := by
  simp only [sub_mulVec,mulVec_add,smul_mulVec,mulVec_smul,hu,smul_zero,
    mulVec_sub,hessian_mulVec_swap S u]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  ring

private theorem subtract_const_degree {R : Type*} [CommRing R] {S u : Vec R[X]} {w : R[X]}
    (hS : ∀ j, (S j).natDegree ≤ 1) (hw : w.natDegree ≤ 1)
    (hu : ∀ j, ∃ a : R, u j = C a) (j : Fin 14) :
    ((S - w • u) j).natDegree ≤ 1 := by
  obtain ⟨a,ha⟩ := hu j
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ha]
  exact (Polynomial.natDegree_sub_le _ _).trans
    (max_le (hS j) ((Polynomial.natDegree_mul_C_le _ _).trans hw))

private theorem mulVec_zero_row {R : Type*} [CommRing R] (B : Mat R)
    (v : Vec R) (i : Fin 14) (hi : ∀ j, B i j = 0) : (B *ᵥ v) i = 0 := by
  simp only [Matrix.mulVec,dotProduct,hi,zero_mul,Finset.sum_const_zero]

private theorem mulVec_affine {R : Type*} [CommRing R] (V : Mat R)
    (w e S u : Vec R) (r : R) (hw : V *ᵥ w = S) (he : V *ᵥ e = u) :
    V *ᵥ (w+r • e) = S+r • u := by
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,hw,he]

private theorem update_last {R : Type*} [Ring R] (w : Vec R) (r : R) :
    (w+(r-w last) • (Pi.single last (1 : R) : Vec R)) last = r := by
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_eq_same,mul_one]
  rw [add_comm,sub_add_cancel]

private theorem conjugate_sub_smul {R : Type*} [CommRing R] (V A B : Mat R) (t : R) :
    Vᵀ*A*V-t • (Vᵀ*B*V) = Vᵀ*(A-t • B)*V := by
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]

private theorem apply_conjugate_shift {R : Type*} [CommRing R] (V : Mat R)
    (S u w : Vec R) (t k : R) (hw : V *ᵥ w = S+(t-k) • u)
    (hu : hessian u *ᵥ u = 0) :
    (Vᵀ*(hessian S-t • hessian u)*V) *ᵥ w = (Vᵀ*hessian S) *ᵥ (S-k • u) := by
  calc
    _ = Vᵀ *ᵥ ((hessian S-t • hessian u) *ᵥ (V *ᵥ w)) := by
      simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
    _ = Vᵀ *ᵥ (hessian S *ᵥ (S-k • u)) := by rw [hw,centre_mulvec S u t k hu]
    _ = _ := Matrix.mulVec_mulVec _ _ _

private theorem last_polar {R : Type*} [CommRing R] (V : Mat R) (S u : Vec R) (k : R)
    (hv : V *ᵥ (Pi.single last (1 : R) : Vec R) = u) (hu : hessian u *ᵥ u = 0) :
    ((Vᵀ*hessian S) *ᵥ (S-k • u)) last = polar S u S := by
  rw [← Matrix.mulVec_mulVec]
  have he (z : Vec R) : (Vᵀ *ᵥ z) last = u ⬝ᵥ z := by
    have hh := Matrix.dotProduct_transpose_mulVec V (Pi.single last (1 : R)) z
    rw [hv,single_dotProduct,one_mul,dotProduct_comm z u] at hh
    exact hh
  rw [he,mulVec_sub,mulVec_smul,hessian_mulVec_swap S u,dotProduct_sub,dotProduct_smul]
  have hz : u ⬝ᵥ (hessian u *ᵥ S) = 0 := by
    rw [← hessian_transpose u,dotProduct_transpose_mulVec,hu,dotProduct_zero]
  rw [hz,smul_zero,sub_zero]
  exact (polar_exchange_outer u S S).trans (polar_exchange_last S S u)

private theorem update_entry {R : Type*} [CommRing R] (L B : Mat R) (t : R) (i j : Fin 14)
    (hz : B i j = 0) : (L-t • B) i j = L i j := by
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,hz,mul_zero,sub_zero]

private theorem update_entry_degree {R : Type*} [CommRing R] (L B : Mat R[X])
    (t : R[X]) (i j : Fin 14) (hL : (L i j).natDegree ≤ 1)
    (hB : (B i j).natDegree ≤ 0) (ht : t.natDegree ≤ 2) :
    ((L-t • B) i j).natDegree ≤ 2 := by
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  exact (Polynomial.natDegree_sub_le _ _).trans
    (max_le (hL.trans (by decide)) (Polynomial.natDegree_mul_le_of_le ht hB))

private theorem conjugate_axis_column {R : Type*} [CommRing R] (V : Mat R)
    (S u w : Vec R) (t : R) (hv : V *ᵥ (Pi.single last (1 : R) : Vec R) = u)
    (hw : V *ᵥ w = S) (hu : hessian u *ᵥ u = 0) :
    (Vᵀ*(hessian S-t • hessian u)*V).col last = (Vᵀ*hessian u*V) *ᵥ w := by
  rw [← Matrix.mulVec_single_one _ last]
  calc
    _ = Vᵀ *ᵥ ((hessian S-t • hessian u) *ᵥ
        (V *ᵥ (Pi.single last (1 : R) : Vec R))) := by
      simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
    _ = Vᵀ *ᵥ (hessian u *ᵥ (V *ᵥ w)) := by
      rw [hv,sub_mulVec,smul_mulVec,hu,smul_zero,sub_zero,hessian_mulVec_swap S u,hw]
    _ = _ := by simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]

private theorem conjugate_shift_symm {R : Type*} [CommRing R] (V : Mat R)
    (S u : Vec R) (t : R) :
    (Vᵀ*(hessian S-t • hessian u)*V)ᵀ = Vᵀ*(hessian S-t • hessian u)*V := by
  simp only [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.transpose_smul,hessian_transpose,Matrix.mul_assoc]

private theorem entry_of_column {R : Type*} (A : Mat R) (v : Vec R) (i j : Fin 14)
    (h : A.col j = v) : A i j = v i :=
  congrArg (fun w : Vec R => w i) h

private theorem supported_last_row {R : Type*} [CommRing R] (A B : Mat R) (w : Vec R)
    (hsym : Aᵀ = A) (hcol : A.col last = B *ᵥ w) (j : Fin 14) (hz : ∀ i, B j i = 0) :
    A last j = 0 := by
  calc
    _ = A j last := congrArg (fun M : Mat R => M j last) hsym
    _ = (B *ᵥ w) j := entry_of_column A (B *ᵥ w) j last hcol
    _ = 0 := mulVec_zero_row B w j hz

private theorem hessian_sub {R : Type*} [CommRing R] (u v : Vec R) :
    hessian (u-v) = hessian u-hessian v := by
  have hn : hessian (-v) = -hessian v := by
    simpa using hessian_smul (-1 : R) v
  rw [sub_eq_add_neg,hessian_add,hn,sub_eq_add_neg]

private theorem hessian_shift {R : Type*} [CommRing R] (S u : Vec R) (t : R) :
    hessian (S-t • u) = hessian S-t • hessian u := by
  rw [hessian_sub,hessian_smul]

private theorem center_expand {R : Type*} [CommRing R] (a b x v u : R) :
    a-b*(v+x*u) = (a-b*v)-(x*b)*u := by
  ring

theorem det_conjugation {R : Type*} [CommRing R] (A V B : Mat R)
    (hA : A = Vᵀ*B*V) (hV : V.det^2 = 1) : A.det = B.det := by
  rw [hA,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  calc
    _ = V.det^2*B.det := by ring
    _ = _ := by rw [hV,one_mul]

private theorem degree_with_cleared {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (g : Vec R[X]) (t : R[X]) (A : Mat R[X]) (ht : t = X*(3*quadratic g))
    (hA : A = CompactSectionRingOps.cleared g) (hK : (quadratic g).natDegree = 1)
    (hbound : (t*A.det).natDegree ≤ 18) : (eliminant g).natDegree ≤ 4 := by
  subst t A
  exact CompactSectionRingOps.degree_from_cleared g hK hbound

/-- An integer basis puts the four supporting indices first and the axis itself last. -/
structure LineBasis (a : Fin 13) where
  V : Mat ℤ
  W : Mat ℤ
  inverse : V * W = 1
  axis : V.col last = direction a
  support : ∀ i j : Fin 14, 4 ≤ i.val ∨ 4 ≤ j.val →
    (Vᵀ*hessian (direction a)*V : Mat ℤ) i j = 0

set_option maxHeartbeats 2400000 in
/-- A nonzero slope of the matching quadratic yields degree at most four. -/
theorem degree_of_nonzero_slope {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (a : Fin 13) (P : LineBasis a) (g : Vec R) (hk : 2*polar g ones (direction a) ≠ 0) :
    (eliminant (alongAxis g a)).natDegree ≤ 4 := by
  generalize hG : alongAxis g a = G
  let f : ℤ →+* R[X] := Int.castRingHom R[X]
  let V := P.V.map f
  let W := P.W.map f
  let v := (C : R →+* R[X]) ∘ g
  let u : Vec R[X] := direction a
  let J : Vec R[X] := ones
  let K := quadratic G
  let c := cubic G
  let D : R[X] := (3 : R[X])*K
  let S := c • J-D • v
  let t : R[X] := (X : R[X])*D
  let B := Vᵀ*hessian u*V
  let L := Vᵀ*hessian S*V
  let A := L-t • B
  have hA_def : A = L-t • B := rfl
  let e : Vec R[X] := Pi.single last 1
  let k := 2*polar g ones (direction a)
  let q := polar g (direction a) g
  have hK : K = C (quadratic g)+X*C k := by
    as_aux_lemma =>
      change quadratic G = _
      rw [← hG]
      exact (height_coefficients g a).1
  have hc : c = C (cubic g)+3*X*C q := by
    as_aux_lemma =>
      change cubic G = _
      rw [← hG]
      exact (height_coefficients g a).2
  have hD : D = 3*(C (quadratic g)+X*C k) := by
    as_aux_lemma =>
      rw [show D = 3*K from rfl,hK]
  have hVW : V*W=1 := by
    as_aux_lemma =>
      change f.mapMatrix P.V * f.mapMatrix P.W = 1
      rw [← map_mul,P.inverse,map_one]
  have hVu : V *ᵥ e = u := by
    as_aux_lemma =>
      rw [show V *ᵥ e = V.col last from Matrix.mulVec_single_one V last]
      funext i
      have h := congrFun P.axis i
      change f (P.V i last) = direction a i
      rw [show P.V i last = direction a i from h]
      exact map_intCast f _
  have hB_map : B = (P.Vᵀ*hessian (direction a)*P.V).map f := by
    as_aux_lemma =>
      simp only [Matrix.map_mul,Matrix.transpose_map,V,B,map_hessian,u]
      have hv : f ∘ (direction a : Vec ℤ) = (direction a : Vec R[X]) := by
        funext i
        exact map_intCast f _
      rw [hv]
  have hB (i j : Fin 14) (hij : 4 ≤ i.val ∨ 4 ≤ j.val) : B i j = 0 := by
    as_aux_lemma =>
      rw [hB_map,Matrix.map_apply,P.support _ _ hij,map_zero]
  have hBdeg (i j : Fin 14) : (B i j).natDegree ≤ 0 := by
    as_aux_lemma =>
      rw [hB_map,Matrix.map_apply]
      change (((P.Vᵀ*hessian (direction a)*P.V : Mat ℤ) i j : ℤ) : R[X]).natDegree ≤ 0
      simp
  have hu : hessian u *ᵥ u = 0 := hessian_direction_mul_direction a
  have hV : V = (P.V.map (Int.castRingHom R)).map C := by
    as_aux_lemma =>
      ext i j
      simp [V,f]
  have hW : W = (P.W.map (Int.castRingHom R)).map C := by
    as_aux_lemma =>
      ext i j
      simp [W,f]
  have hVdeg (i j : Fin 14) : (V i j).natDegree ≤ 0 := by
    as_aux_lemma =>
      rw [hV,Matrix.map_apply]
      simp
  have hWdeg (i j : Fin 14) : (W i j).natDegree ≤ 0 := by
    as_aux_lemma =>
      rw [hW,Matrix.map_apply]
      simp
  have hSdeg (i : Fin 14) : (S i).natDegree ≤ 1 := by
    as_aux_lemma =>
      simp only [S,J,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ones,mul_one,v,Function.comp_apply,hD,hc]
      compute_degree
  have hHLdeg (i j : Fin 14) : ((Vᵀ*hessian S) i j).natDegree ≤ 1 := by
    as_aux_lemma =>
      have he : Vᵀ*hessian S = c • (Vᵀ*hessian J) - D • (Vᵀ*hessian v) := by
        simp only [S,hessian_sub,hessian_smul,Matrix.mul_sub,Matrix.mul_smul]
      rw [he]
      have hj : Vᵀ*hessian J = ((P.V.map (Int.castRingHom R))ᵀ*hessian (ones : Vec R)).map C := by
        rw [hV,Matrix.map_mul,Matrix.transpose_map,map_hessian,C_ones]
      have hv : Vᵀ*hessian v = ((P.V.map (Int.castRingHom R))ᵀ*hessian g).map C := by
        rw [hV,Matrix.map_mul,Matrix.transpose_map,map_hessian]
      simp only [hj,hv,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,hc,hD]
      compute_degree
  have hL (i j : Fin 14) : (L i j).natDegree ≤ 1 := by
    as_aux_lemma =>
      change ((Vᵀ*hessian S*V) i j).natDegree ≤ 1
      rw [Matrix.mul_apply]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro l _
      exact Polynomial.natDegree_mul_le_of_le (hHLdeg i l) (hVdeg l j)
  let w := W *ᵥ S
  let w₁ := w+(t-w last) • e
  let A₁ := A.updateCol last (A *ᵥ w₁)
  have hconj : A = Vᵀ*(hessian S-t • hessian u)*V := conjugate_sub_smul V _ _ t
  have hVS : V *ᵥ w = S := by
    as_aux_lemma =>
      rw [show w = W *ᵥ S from rfl,Matrix.mulVec_mulVec,hVW,one_mulVec]
  have hVw : V *ᵥ w₁ = S+(t-w last) • u := by
    as_aux_lemma =>
      change V *ᵥ (w+(t-w last) • e) = _
      exact mulVec_affine V w e S u (t-w last) hVS hVu
  have hw₁ : w₁ last = t := update_last w t
  have hAu : A *ᵥ w₁ = (Vᵀ*hessian S) *ᵥ (S-w last • u) := by
    as_aux_lemma =>
      exact (congrArg (fun M : Mat R[X] => M *ᵥ w₁) hconj).trans
        (apply_conjugate_shift V S u w₁ t (w last) hVw hu)
  have hnewdeg (i : Fin 14) : ((A *ᵥ w₁) i).natDegree ≤ 2 := by
    as_aux_lemma =>
      rw [hAu]
      have hwj : (w last).natDegree ≤ 1 := vec_degree W S hWdeg hSdeg last
      have hu₀ (j : Fin 14) : ∃ b : R, u j = C b :=
        ⟨direction a j, congrFun (C_direction (R := R) a).symm j⟩
      exact vec_degree _ _ hHLdeg (subtract_const_degree hSdeg hwj hu₀) i
  have hlastEq : (A *ᵥ w₁) last = polar S u S := by
    as_aux_lemma =>
      exact (congrFun hAu last).trans (last_polar V S u (w last) hVu hu)
  have hlastSmall : ((A *ᵥ w₁) last).natDegree ≤ 1 := by
    as_aux_lemma =>
      have hform (r s : R[X]) :
          polar (r • J-s • v) u (r • J-s • v) =
            r^2*polar J u J - r*s*(polar J u v+polar v u J)+s^2*polar v u v := by
        simp only [polar,mulVec_sub,mulVec_smul,dotProduct_sub,sub_dotProduct,
          dotProduct_smul,smul_dotProduct,smul_eq_mul]
        ring
      have hJ : polar J u J = 0 := by
        rw [polar_exchange_outer J u J,polar_exchange_last J u J,polar_exchange_outer J J u]
        simp [J,polar,hessian_ones_mulVec_ones]
      have hq : polar v u v = C q := by
        dsimp only [v]
        rw [show u = (C : R →+* R[X]) ∘ direction a from (C_direction a).symm,← map_polar]
      have hku : polar J u v+polar v u J = C k := by
        rw [polar_exchange_outer J u v,polar_exchange_last v u J]
        dsimp only [v,J]
        rw [show u = (C : R →+* R[X]) ∘ direction a from (C_direction a).symm,← C_ones,← map_polar]
        simp only [k,map_mul,map_ofNat]
        ring
      have hcancel : D*C q-c*C k = C (3*quadratic g*q-cubic g*k) := by
        rw [hD,hc]
        simp only [map_sub,map_mul,map_ofNat]
        ring
      rw [hlastEq,show S = c • J-D • v from rfl,hform,hJ,mul_zero,zero_sub,hku,hq]
      have he : -(c*D*C k)+D^2*C q = D*(D*C q-c*C k) := by ring
      rw [he,hcancel,hD]
      compute_degree
  have hcUpper (i j : Fin 14) (hs : ¬ j.val < 4) : (A i j).natDegree ≤ 1 := by
    as_aux_lemma =>
      have he := congrArg (fun M : Mat R[X] => M i j) hA_def
      exact (congrArg Polynomial.natDegree
        (he.trans (update_entry L B t i j (hB i j (Or.inr (Nat.le_of_not_gt hs)))))).le.trans
        (hL i j)
  have hcBound (i j : Fin 14) : (A i j).natDegree ≤ 2 := by
    as_aux_lemma =>
      have he := congrArg (fun M : Mat R[X] => M i j) hA_def
      have ht : t.natDegree ≤ 2 := by dsimp [t]; rw [hD]; compute_degree
      exact (congrArg Polynomial.natDegree he).le.trans
        (update_entry_degree L B t i j (hL i j) (hBdeg i j) ht)
  have hlastBound (j : Fin 14) : (A last j).natDegree ≤ 1 := by
    as_aux_lemma =>
      have he := congrArg (fun M : Mat R[X] => M last j) hA_def
      exact (congrArg Polynomial.natDegree
        (he.trans (update_entry L B t last j (hB last j (Or.inl (by decide)))))).le.trans
        (hL last j)
  have hlastZero (j : Fin 14) (hj : 4 ≤ j.val) : A last j = 0 := by
    as_aux_lemma =>
      have hsym : Aᵀ = A := (congrArg Matrix.transpose hconj).trans
        ((conjugate_shift_symm V S u t).trans hconj.symm)
      have hcol : A.col last = B *ᵥ w :=
        (congrArg (fun M : Mat R[X] => M.col last) hconj).trans
          (conjugate_axis_column V S u w t hVu hVS hu)
      exact supported_last_row A B w hsym hcol j (fun i => hB j i (Or.inl hj))
  have hdetbound : A₁.det.natDegree ≤ 18 :=
    degree_update A _ hcUpper hcBound hnewdeg hlastBound hlastSmall hlastZero
  have hKdeg : K.natDegree = 1 := by
    as_aux_lemma =>
      have hg : K.natDegree ≤ 1 := by rw [hK]; compute_degree
      exact le_antisymm hg (le_natDegree_of_ne_zero (by simpa [hK,Polynomial.coeff_X_mul,k] using hk))
  let A₀ := CompactSectionRingOps.cleared G
  have hA_eq : A = Vᵀ*A₀*V := by
    as_aux_lemma =>
      have he : CompactSectionRingOps.center G = S - t • u := by
        change c • J-D • G = _
        funext i
        have hGi : G i = v i + X*u i := by
          rw [← hG]
          simp only [alongAxis,Pi.add_apply,Pi.smul_apply,smul_eq_mul,v,u,C_direction]
        change c*J i-D*G i = (c*J i-D*v i)-(X*D)*u i
        exact (congrArg (fun r : R[X] => c*J i-D*r) hGi).trans (center_expand _ _ _ _ _)
      have hh : A₀ = hessian (S-t • u) :=
        (CompactSectionRingOps.cleared_eq G).trans (congrArg (hessian (K := R[X])) he)
      exact hconj.trans (congrArg (fun M : Mat R[X] => Vᵀ*M*V)
        ((hh.trans (hessian_shift S u t)).symm))
  have hdetV : V.det^2 = 1 := by
    as_aux_lemma =>
      have hZ := congrArg Matrix.det P.inverse
      rw [Matrix.det_mul,Matrix.det_one] at hZ
      have hz : P.V.det^2 = 1 := by
        obtain hh | hh := Int.isUnit_eq_one_or (IsUnit.of_mul_eq_one _ hZ)
        · rw [hh,one_pow]
        · rw [hh]; norm_num
      have hm := congrArg f hz
      simpa only [map_pow,RingHom.map_det,RingHom.mapMatrix_apply,map_one,V] using hm
  have hA_det : A.det = A₀.det := det_conjugation A V A₀ hA_eq hdetV
  have hb : (t*A₀.det).natDegree ≤ 18 :=
    scaled_degree_bound A w₁ t A₀.det hw₁ hA_det hdetbound
  exact degree_with_cleared G t A₀ rfl rfl hKdeg hb

end OMA.MDO4.CompactSectionDegreeAlgebra

/- Small integral bases and nonzero slope witnesses for the matching Hessian. -/

namespace OMA.MDO4.CompactSectionDegreeData

open Matrix SpectralCubic SpectralMatching EliminantAxisDegree
open scoped Matrix
open CompactSectionDegreeAlgebra (LineBasis)

private abbrev Mat := Matrix (Fin 14) (Fin 14) ℤ

private def decode (row : Fin 14 → ℕ) : Mat :=
  Matrix.of fun i j => (((row i >>> (4*j.val)) % 16 : ℕ) : ℤ)-8

private def bases : Fin 13 → Fin 14 → ℕ := ![![42934316431870089, 42934316447598728, 38150341355210904, 38150345381742984, 38430716820293768, 42934316448647304, 42934316464375944, 38430717088663688, 38430721115195528, 38430785539704968, 38431816331856008, 38448309006272648, 38430716820232328, 38712191796938888],
  ![42916659553994889, 38430716820293768, 38430716821276808, 38430716837005448, 38430717088663688, 38430721115195528, 38430716820228248, 38430785539704968, 38430716820228488, 38431816331856008, 38448309006272648, 38712191796938888, 42934316447598728, 38430716820232328],
  ![42934316447598728, 38430716820293768, 42934316448647304, 38430716837005448, 38430717088663688, 38430721115195528, 38430716820228233, 38430785539704968, 38431816331856008, 38430716820228248, 38448309006272648, 38430716820228488, 38430716820232328, 38712191796938888],
  ![42950740671039625, 42934316447598728, 42934316447664264, 42934316448647304, 42934316464375944, 38430717088663704, 38430717088663688, 38430785539705224, 38430721115195528, 38430785539704968, 38431816331860104, 38431816331856008, 38448309006272648, 38712191796938888],
  ![42951908615882889, 42934316447598728, 38430716820293768, 38430716821276808, 38430716837005448, 38430717088663704, 38430717088663688, 38430721115195784, 38430721115195528, 38430785539704968, 38712191796942984, 38431816331856008, 38448309006272648, 38712191796938888],
  ![42951839897454729, 38430716821276824, 38430716820293768, 38430717088663944, 38712191796942984, 42934316447598728, 38430716821276808, 38430716837005448, 38430717088663688, 38430721115195528, 38430785539704968, 38431816331856008, 38448309006272648, 38712191796938888],
  ![42950804828096649, 38430716821276824, 42934316447598728, 38431816331856264, 38430721115199624, 42934316447664264, 38430716821276808, 42934316464375944, 38430717088663688, 38430721115195528, 42934385167075464, 38431816331856008, 38448309006272648, 38712191796938888],
  ![38430716820293768, 38149241861343369, 42933285655447704, 42934316447598728, 38430716821276808, 38430712810473864, 38430716837005448, 38430717088663688, 38430721115195528, 38430716820232328, 42934385167075464, 42935415959226504, 38448309006272648, 38712191796938888],
  ![38430716820293768, 38430716821276808, 38430716820228233, 38430716820228248, 38430716837005448, 38430717088663688, 38430721115195528, 38430785539704968, 38431816331856008, 42934316447598728, 38430716820228488, 38430716820232328, 38448309006272648, 38712191796938888],
  ![38448240285812873, 42934316447598728, 38430716820293768, 42934316448647304, 38430716837005448, 38430716820228248, 38430789566237064, 38430717088663688, 38430721115195528, 38430785539704968, 38430716820232328, 38431816331856008, 38448309006272648, 38712191796938888],
  ![38448235991894153, 38430716820228248, 38430716820293768, 38430716820228488, 38712196090861704, 42934316447598728, 38430716821276808, 38430716837005448, 38430717088663688, 38430721115195528, 42934385167075464, 38431816331856008, 38448309006272648, 38712191796938888],
  ![38430712542103689, 38429617578084504, 38430716820293768, 42934316447598728, 38430716821276808, 38430716837005448, 38430717088663688, 38430721115195528, 42934385167075464, 38431816331856008, 38430716820228488, 38448309006272648, 38712191796938888, 38430716820232328],
  ![38430716804565129, 38430716820293768, 38430716821276808, 38430716820228248, 38430716837005448, 38430652664154504, 38430717088663688, 38430721115195528, 38430716820232328, 38430785539704968, 42934316447598728, 38431816331856008, 38448309006272648, 43215791424309384]]

private def inverses : Fin 13 → Fin 14 → ℕ := ![![38430716835956857, 42933216935905672, 42933212909377672, 38712191796938888, 38430716820293768, 38430716821276792, 38430716837005432, 38430717088663688, 38430721115195528, 38430785539704968, 38431816331856008, 38448309006272648, 42934316447598728, 38430716820228248],
  ![38150341622601337, 38430716837005448, 38430721115195528, 42934316447598728, 38430716820228248, 38430716820228488, 38430716820232328, 38430716820293768, 38430716821276808, 38430717088663688, 38430785539704968, 38431816331856008, 38448309006272648, 38712191796938888],
  ![38430716837005448, 38430785539704968, 38448309006272648, 38712191796938888, 38430716820228248, 38430716820228487, 38430716820232328, 38430716820293768, 38430716821276808, 38430717088663688, 38430721115195528, 38431816331856008, 42934316447598728, 38430716820228233],
  ![38166902732261257, 38430716804499592, 38430648369186952, 38414224145811592, 38430716820228472, 38430716820232312, 38430716820293752, 38430716837005448, 38430721115195528, 38430785539704968, 38448309006272648, 38712191796938888, 42934316447598728, 38430716820228248],
  ![38149241843586937, 38430716804499592, 38430712793696392, 33928216704485512, 38430716820228488, 38430716820232328, 38430716820293768, 38430716837005448, 38430721115195528, 38430785539704968, 38448309006272648, 38712191796938888, 42934316447598728, 38430716820228248],
  ![38150341622531977, 38430716803451032, 38430712525265032, 33927117192923272, 38430716820228488, 38430716837005448, 38430717088663688, 38430721115195528, 38430785539704968, 38431816331856008, 38448309006272648, 38712191796938888, 42934316447598728, 38430716821276808],
  ![38166902732261257, 38430716803451032, 38413124634187912, 38430648100817032, 38430716821276552, 38430716837005448, 38430717088663432, 38430721115195528, 38430785539704968, 38431816331855752, 38448309006272648, 38712191796938888, 42934316447598728, 38430716820228488],
  ![42934316430755992, 38447209494641032, 38430720831031432, 38430785539704968, 38430716820228233, 38430716820293768, 38430716837005448, 38430717088663688, 38430721115195528, 38431816331851912, 38448309006268552, 38712191796938888, 42934316447598728, 38430716820232328],
  ![38430716820228488, 38430716820232328, 38431816331856008, 38448309006272648, 38430716820228233, 38430716820228248, 38430716820293768, 38430716821276808, 38430716837005448, 38430717088663688, 38430721115195528, 38712191796938888, 42934316447598728, 38430785539704968],
  ![38149310562998137, 38430716821276808, 38430644090996872, 38431816331856008, 38430716820228488, 38430716820232312, 38430716820293768, 38430717088663688, 38430721115195528, 38430785539704968, 38448309006272648, 38712191796938888, 42934316447598728, 38430716820228248],
  ![38150410073573257, 38430716820228248, 38430716820232328, 33927048490223752, 38430716820228488, 38430716837005448, 38430717088663688, 38430721115195528, 38430785539704968, 38431816330807432, 38448309006272648, 38712191796938888, 42934316447598728, 38430716821276808],
  ![38430717087614857, 38430785522862232, 38431816331856008, 42934316447598728, 38430716820228488, 38430716820293768, 38430716821276808, 38430716837005448, 38430717088663688, 38430721115191432, 38430785539704968, 38448309006272648, 38712191796938888, 38430716820232328],
  ![38430716820293497, 38430716820232328, 38430785255540872, 38430721115195528, 38430716820228248, 38430716820228488, 38430716820293768, 38430716837005448, 38430717088663688, 38430785539704968, 38448309006272648, 38712191796938888, 42933216935970952, 38431816331856008]]

def position : Fin 13 → Fin 14 := ![0, 0, 6, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0]

private def U (a : Fin 13) : Mat := decode (bases a)
private def W (a : Fin 13) : Mat := decode (inverses a)

set_option maxRecDepth 25000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem inverse_data (a : Fin 13) : U a*W a = 1 := by
  fin_cases a <;> decide +kernel

private theorem axis_data (a : Fin 13) : (U a).col 13 = direction a := by
  fin_cases a <;> decide +kernel

private theorem support_data (a : Fin 13) (i j : Fin 14) (h : 4 ≤ i.val ∨ 4 ≤ j.val) :
    ((U a)ᵀ*hessian (direction a)*U a : Mat) i j = 0 := by
  have he : ∀ i j : Fin 14, (if 4 ≤ j.val then
      (hessian (direction a)*U a : Mat) i j else 0) = 0 := by
    fin_cases a <;> decide +kernel
  have zero_column (i j : Fin 14) (hj : 4 ≤ j.val) :
      ((U a)ᵀ*hessian (direction a)*U a : Mat) i j = 0 := by
    have hh (k : Fin 14) : (hessian (direction a)*U a : Mat) k j = 0 := by
      simpa only [if_pos hj] using he k j
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp only [hh,mul_zero,Finset.sum_const_zero]
  rcases h with hi | hj
  · have hs : ((U a)ᵀ*hessian (direction a)*U a : Mat)ᵀ =
        (U a)ᵀ*hessian (direction a)*U a := by
      simp only [Matrix.transpose_mul,Matrix.transpose_transpose,
        hessian_transpose,Matrix.mul_assoc]
    calc
      _ = ((U a)ᵀ*hessian (direction a)*U a : Mat) j i :=
        (congrArg (fun M : Mat => M j i) hs)
      _ = 0 := zero_column j i hi
  · exact zero_column i j hj

/-- A support-preserving integer coordinate basis for each ordinary direction. -/
def data (a : Fin 13) : LineBasis a :=
  ⟨U a,W a,inverse_data a,axis_data a,support_data a⟩

/-- Exactly the principal and crossed axes use the degree-four reduction. -/
def reduced (a : Fin 13) : Prop := a.val < 3 ∨ 7 ≤ a.val

theorem nonzero_polar (a : Fin 13) (h : reduced a) :
    polar (Pi.single (position a) (1 : ℤ)) ones (direction a) ≠ 0 := by
  have he : (if a.val < 3 ∨ 7 ≤ a.val then
      polar (Pi.single (position a) (1 : ℤ)) ones (direction a) else 1) ≠ 0 := by
    fin_cases a <;> decide +kernel
  change a.val < 3 ∨ 7 ≤ a.val at h
  simpa only [if_pos h] using he

end OMA.MDO4.CompactSectionDegreeData

/- Specialize away the nonzero slope condition for the principal and crossed axes. -/

namespace OMA.MDO4.CompactSectionDegree

open Matrix Polynomial SpectralCubic SpectralEliminant EliminantAxisDegree
open CompactSectionDegreeData (data position reduced nonzero_polar)
open CompactSectionDegreeAlgebra (degree_of_nonzero_slope)
open scoped Matrix Polynomial

private abbrev Vec (R : Type*) := Fin 14 → R

private theorem map_ones {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f ∘ (ones : Vec R) = ones := by funext i; simp [ones]

private theorem map_direction {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : Fin 13) :
    f ∘ (direction a : Vec R) = direction a := by funext i; simp [direction]

private theorem map_single_one {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i : Fin 14) :
    f ∘ (Pi.single i 1 : Vec R) = Pi.single i 1 := by
  funext j
  by_cases hj : j=i
  · subst j; simp
  · simp [Pi.single_eq_of_ne hj]

/-- The eliminant has degree at most four in every principal or crossed direction. -/
theorem eliminant_natDegree_le_four {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (g : Vec R) (a : Fin 13) (ha : reduced a) :
    (eliminant (alongAxis g a)).natDegree ≤ 4 := by
  let w : Vec R := Pi.single (position a) 1
  let u : Vec R := direction a
  have hw : polar w ones u ≠ 0 := by
    have hmap := map_polar (Int.castRingHom R) (Pi.single (position a) (1 : ℤ)) ones (direction a)
    rw [map_single_one,map_ones,map_direction] at hmap
    rw [show polar w ones u = _ from hmap.symm]
    exact Int.cast_ne_zero.mpr (nonzero_polar a ha)
  let c : R →+* R[X] := Polynomial.C
  let G : Vec R[X] := (c ∘ g) + (Polynomial.X : R[X]) • (c ∘ w)
  have hslope : 2*polar G ones (direction a) ≠ 0 := by
    have he : polar G ones (direction a) =
        Polynomial.C (polar g ones u)+Polynomial.X*Polynomial.C (polar w ones u) := by
      have hlin : polar G ones (direction a) = polar (c ∘ g) ones (direction a)+
          Polynomial.X*polar (c ∘ w) ones (direction a) := by
        simp only [G,polar,add_dotProduct,smul_dotProduct,smul_eq_mul]
      rw [hlin,← map_ones c,← map_direction c a,← map_polar,← map_polar]
    refine mul_ne_zero (by norm_num) fun hz => hw ?_
    have h := congrArg (fun p : R[X] => p.coeff 1) (he.symm.trans hz)
    simpa using h
  have hd := degree_of_nonzero_slope a (data a) G hslope
  let e : R[X] →+* R := Polynomial.evalRingHom 0
  let f : R[X][X] →+* R[X] := Polynomial.mapRingHom e
  have hG (i : Fin 14) : e (G i) = g i := by
    simp [G,c,e,Pi.smul_apply,smul_eq_mul]
  have hu (i : Fin 14) : e (direction a i) = (direction a : Vec R) i := by
    simpa using congrFun (map_direction e a) i
  have hF : f ∘ alongAxis G a = alongAxis g a := by
    funext i
    change Polynomial.map e (Polynomial.C (G i) + Polynomial.X *
      Polynomial.C ((direction a : Vec R[X]) i)) =
      Polynomial.C (g i) + Polynomial.X * Polynomial.C ((direction a : Vec R) i)
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,Polynomial.map_C,hG,hu]
  have hm : Polynomial.map e (eliminant (alongAxis G a)) = eliminant (alongAxis g a) := by
    change f (eliminant (alongAxis G a)) = _
    rw [map_eliminant,hF]
  rw [← hm]
  exact Polynomial.natDegree_map_le.trans hd

end OMA.MDO4.CompactSectionDegree

/- Transfer the nonsingleton univariate bound to a multivariate section. -/

namespace OMA.MDO4.CompactSectionDegreeOf

open scoped BigOperators
open MvPolynomial EliminantAxisDegree

private abbrev Remaining {s : ℕ} (a : Fin s) := {b : Fin s // b ≠ a}
private abbrev Coefficients {s : ℕ} (a : Fin s) := MvPolynomial (Remaining a) ℤ

private noncomputable def isolate {s : ℕ} (a : Fin s) :
    MvPolynomial (Fin s) ℤ →+* Polynomial (Coefficients a) :=
  (optionEquivLeft ℤ (Remaining a)).toRingEquiv.toRingHom.comp
    (rename (Equiv.optionSubtypeNe a).symm).toRingHom

private theorem isolate_C {s : ℕ} (a : Fin s) (z : ℤ) : isolate a (C z) = Polynomial.C (C z) := by
  change optionEquivLeft ℤ (Remaining a) (rename (Equiv.optionSubtypeNe a).symm (C z)) = _
  rw [rename_C, optionEquivLeft_C]

private theorem isolate_self {s : ℕ} (a : Fin s) : isolate a (X a) = Polynomial.X := by
  change optionEquivLeft ℤ (Remaining a) (rename (Equiv.optionSubtypeNe a).symm (X a)) = _
  rw [rename_X, Equiv.optionSubtypeNe_symm_apply, dif_pos rfl, optionEquivLeft_X_none]

private theorem isolate_other {s : ℕ} (a b : Fin s) (h : b ≠ a) :
    isolate a (X b) = Polynomial.C (X ⟨b, h⟩) := by
  change optionEquivLeft ℤ (Remaining a) (rename (Equiv.optionSubtypeNe a).symm (X b)) = _
  rw [rename_X, Equiv.optionSubtypeNe_symm_apply, dif_neg h, optionEquivLeft_X_some]

private theorem sectionGap_alongAxis {s : ℕ} (axes : Fin s → Fin 13) (a : Fin s) :
    ∃ g : Fin 14 → Coefficients a,
      (isolate a) ∘ SpectralCoefficientBound.sectionGap axes = alongAxis g (axes a) ∧
        SpectralCubic.quadratic g ≠ 0 := by
  let e (j : Fin 14) := BlockGapCoordinates.exceptionalInt (SpectralMatching.basisIndex j)
  let w (b : Fin s) (j : Fin 14) := BlockGapCoordinates.ordinaryInt (axes b) (SpectralMatching.basisIndex j)
  let term (b : Fin s) (j : Fin 14) : Coefficients a :=
    if h : b = a then 0 else X (⟨b, h⟩ : Remaining a) * C (w b j)
  let g (j : Fin 14) : Coefficients a := C (e j) + ∑ b : Fin s, term b j
  have hn : SpectralCubic.quadratic g ≠ 0 := by
    let f : Coefficients a →+* ℤ := MvPolynomial.eval (fun _ => 0)
    have he : f ∘ g = e := by
      funext i
      have hterm (b : Fin s) : f (term b i) = 0 := by
        by_cases hb : b = a <;> simp [term, hb, f]
      change f (C (e i) + ∑ b : Fin s, term b i) = e i
      rw [map_add, map_sum]
      simp only [hterm, Finset.sum_const_zero, add_zero, f, eval_C]
    have hon : f ∘ SpectralCubic.ones = SpectralCubic.ones := by
      funext i
      simp [SpectralCubic.ones]
    have hq : SpectralCubic.quadratic e = (2 : ℤ) := by
      change SpectralCubic.quadratic (fun j =>
        BlockGapCoordinates.exceptionalInt (SpectralMatching.basisIndex j)) = _
      decide +kernel
    intro hz
    have hh := SpectralEliminant.map_polar f g SpectralCubic.ones g
    change f (SpectralCubic.quadratic g) = _ at hh
    rw [hz, map_zero, he, hon] at hh
    change 0 = SpectralCubic.quadratic e at hh
    rw [hq] at hh
    exact (by decide : (0 : ℤ) ≠ 2) hh
  refine ⟨g, ?_, hn⟩
  funext j
  have hterm (b : Fin s) : isolate a (X b * C (w b j)) = Polynomial.C (term b j) +
      (if b = a then Polynomial.X * Polynomial.C (C (w a j)) else 0) := by
    by_cases h : b = a
    · subst b
      simp [term, isolate_self]
    · simp [term, h, isolate_other a b h, Polynomial.C_mul]
  have hdir : direction (R := Coefficients a) (axes a) j = C (w a j) := by
    change (w a j : Coefficients a) = C (w a j)
    exact (map_intCast (C : ℤ →+* Coefficients a) (w a j)).symm
  change isolate a (C (e j) + ∑ b : Fin s, X b * C (w b j)) =
    Polynomial.C (g j) + Polynomial.X * Polynomial.C (direction (axes a) j)
  simp only [map_add, isolate_C, map_sum, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, g, hdir, add_assoc]

/-- Matching degree four on principal and crossed coordinates and degree six on singletons. -/
def degree (a : Fin 13) : ℕ := if a.val < 3 ∨ 7 ≤ a.val then 4 else 6

/-- On actual ordinary sections the isolated height quadratic has nonzero constant term. -/
theorem eliminant_degreeOf_of_line_bound {s : ℕ} (axes : Fin s → Fin 13) (a : Fin s)
    (h : ∀ (g : Fin 14 → MvPolynomial {b : Fin s // b ≠ a} ℤ),
      SpectralCubic.quadratic g ≠ 0 →
        (SpectralEliminant.eliminant (alongAxis g (axes a))).natDegree ≤ degree (axes a)) :
    degreeOf a (SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes)) ≤ degree (axes a) := by
  rw [degreeOf_eq_natDegree]
  change ((isolate a) (SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes))).natDegree ≤ _
  obtain ⟨g, hg, hK⟩ := sectionGap_alongAxis axes a
  rw [SpectralEliminant.map_eliminant, hg]
  exact h g hK

theorem eliminant_degreeOf {s : ℕ} (axes : Fin s → Fin 13) (a : Fin s) :
    degreeOf a (SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes)) ≤ degree (axes a) := by
  rw [degreeOf_eq_natDegree]
  change ((isolate a) (SpectralEliminant.eliminant (SpectralCoefficientBound.sectionGap axes))).natDegree ≤ _
  obtain ⟨g, hg, _⟩ := sectionGap_alongAxis axes a
  rw [SpectralEliminant.map_eliminant, hg]
  by_cases h : (axes a).val < 3 ∨ 7 ≤ (axes a).val
  · rw [degree,if_pos h]
    exact CompactSectionDegree.eliminant_natDegree_le_four g (axes a) h
  · rw [degree,if_neg h]
    exact eliminant_natDegree_alongAxis g (axes a)

end OMA.MDO4.CompactSectionDegreeOf
