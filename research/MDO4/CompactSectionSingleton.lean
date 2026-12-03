import MDO4.CompactSectionDegrees
import MDO4.CompactSectionSingletonData

/-! A singleton matching direction has two constant columns forced into the variable rows. -/
namespace OMA.MDO4.CompactSectionSingleton

open Matrix Polynomial SpectralMatching SpectralCubic SpectralEliminant EliminantAxisDegree
open CompactSectionDegreeAlgebra (height_coefficients det_conjugation)
open scoped BigOperators Matrix Polynomial

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private abbrev Vec (R : Type*) := Fin 14 → R
private abbrev Mat (R : Type*) := Matrix (Fin 14) (Fin 14) R

private noncomputable def pencil {R : Type*} [CommRing R] (A B : Mat R) : Mat R[X] :=
  A.map (Polynomial.C : R →+* R[X]) + (X : R[X]) • B.map (Polynomial.C : R →+* R[X])

private theorem pencil_entry {R : Type*} [CommRing R] (A B : Mat R) (i j : Fin 14) :
    pencil A B i j = C (A i j) + X*C (B i j) := by
  simp only [pencil,Matrix.add_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]

private def cap (i : Fin 14) : ℕ := if i.val < 6 then 0 else 1

private theorem cap_sum : (∑ i : Fin 14, cap i) = 8 := by decide +kernel

private theorem pencil_degree {R : Type*} [CommRing R] (A B : Mat R)
    (hr : ∀ i j : Fin 14, i.val < 6 → B i j = 0)
    (hc : ∀ i j : Fin 14, j = 0 ∨ j = 1 → B i j = 0)
    (hz : ∀ i j : Fin 14, i.val < 6 → j = 0 ∨ j = 1 → A i j = 0) :
    (pencil A B).det.natDegree ≤ 6 := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  let d : Fin 14 → ℕ := fun j => (pencil A B (σ j) j).natDegree
  let r : Finset (Fin 14) := (Finset.univ.erase 0).erase 1
  have hr0 : (0 : Fin 14) ∈ Finset.univ := Finset.mem_univ _
  have hr1 : (1 : Fin 14) ∈ Finset.univ.erase 0 := by decide
  have hentry (j : Fin 14) : d j ≤ cap (σ j) := by
    change (pencil A B (σ j) j).natDegree ≤ _
    rw [pencil_entry, cap]
    split_ifs with h
    · simp [hr _ _ h]
    · compute_degree
  have hc0 : d 0 = 0 := by
    change (pencil A B (σ 0) 0).natDegree = 0
    rw [pencil_entry, hc _ _ (Or.inl rfl)]
    simp
  have hc1 : d 1 = 0 := by
    change (pencil A B (σ 1) 1).natDegree = 0
    rw [pencil_entry, hc _ _ (Or.inr rfl)]
    simp
  have hp : (∏ j : Fin 14, pencil A B (σ j) j).natDegree ≤ 6 := by
    by_cases h0 : (σ 0).val < 6
    · have he : pencil A B (σ 0) 0 = 0 := by
        simp [pencil_entry, hz _ _ h0 (Or.inl rfl), hc _ _ (Or.inl rfl)]
      have hprod : (∏ j : Fin 14, pencil A B (σ j) j) = 0 :=
        Finset.prod_eq_zero hr0 he
      rw [hprod]
      simp
    by_cases h1 : (σ 1).val < 6
    · have he : pencil A B (σ 1) 1 = 0 := by
        simp [pencil_entry, hz _ _ h1 (Or.inr rfl), hc _ _ (Or.inr rfl)]
      have hprod : (∏ j : Fin 14, pencil A B (σ j) j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 14)) he
      rw [hprod]
      simp
    have htotal : (∑ j : Fin 14, cap (σ j)) = 8 := (Equiv.sum_comp σ cap).trans cap_sum
    have hrow0 : cap (σ 0) = 1 := by simp [cap,h0]
    have hrow1 : cap (σ 1) = 1 := by simp [cap,h1]
    have ht0 := Finset.sum_erase_add (Finset.univ : Finset (Fin 14)) (fun j => cap (σ j)) hr0
    have ht1 := Finset.sum_erase_add (Finset.univ.erase (0 : Fin 14)) (fun j => cap (σ j)) hr1
    rw [htotal,hrow0] at ht0
    rw [hrow1] at ht1
    have hremaining : (∑ j ∈ r, cap (σ j)) ≤ 6 := by unfold r; omega
    have hd0 := Finset.sum_erase_add (Finset.univ : Finset (Fin 14)) d hr0
    have hd1 := Finset.sum_erase_add (Finset.univ.erase (0 : Fin 14)) d hr1
    rw [hc0,add_zero] at hd0
    rw [hc1,add_zero] at hd1
    apply (Polynomial.natDegree_prod_le _ _).trans
    change (∑ j, d j) ≤ 6
    rw [← hd0, ← hd1]
    exact (Finset.sum_le_sum (fun j _ => hentry j)).trans hremaining
  obtain he | he := Int.units_eq_one_or (Equiv.Perm.sign σ)
  · simpa [he] using hp
  · simpa [he] using hp

private theorem hessian_sub {R : Type*} [CommRing R] (v w : Vec R) :
    hessian (v-w) = hessian v - hessian w := by
  have hn : hessian (-w) = -hessian w := by simpa using hessian_smul (-1 : R) w
  rw [sub_eq_add_neg,hessian_add,hn,sub_eq_add_neg]

private theorem map_kernel {R : Type*} [CommRing R] (A V : Mat ℤ) (f : ℤ →+* R)
    (h : ∀ i j : Fin 14, j.val < 6 → (A*V) i j = 0) (i j : Fin 14) (hj : j.val < 6) :
    (A.map f * V.map f) i j = 0 := by
  rw [← Matrix.map_mul,Matrix.map_apply,h i j hj,map_zero]

private theorem left_from_right {R : Type*} [CommRing R] (A V : Mat R) (hA : Aᵀ = A)
    (h : ∀ i j : Fin 14, j.val < 6 → (A*V) i j = 0) (i j : Fin 14) (hi : i.val < 6) :
    (Vᵀ*A) i j = 0 := by
  have hh : (A*V)ᵀ = Vᵀ*A := by rw [Matrix.transpose_mul,hA]
  calc
    _ = (A*V) j i := (congrArg (fun M : Mat R => M i j) hh).symm
    _ = 0 := h j i hi

private theorem combination_kernel {R : Type*} [CommRing R] (A B V : Mat R)
    (c d : R) (ha : ∀ i j : Fin 14, j.val < 6 → (A*V) i j = 0)
    (hb : ∀ i j : Fin 14, j.val < 6 → (B*V) i j = 0) (i j : Fin 14) (hj : j.val < 6) :
    ((c • A-d • B)*V) i j = 0 := by
  simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    ha i j hj,hb i j hj,mul_zero,sub_zero]

private theorem constant_column {R : Type*} [CommRing R] (V : Mat R) (g u : Vec R)
    (c d : R) (p : Fin 14) (hc : V.col p = u) (hu : hessian ones *ᵥ u = 0)
    (hk : ∀ i j : Fin 14, i.val < 6 → (Vᵀ*hessian u) i j = 0) (i : Fin 14) (hi : i.val < 6) :
    (Vᵀ*hessian (c • ones-d • g)*V : Mat R) i p = 0 := by
  have hlin : hessian (c • ones-d • g) *ᵥ u = (-d) • (hessian u *ᵥ g) := by
    rw [hessian_sub,hessian_smul,hessian_smul,sub_mulVec,smul_mulVec,smul_mulVec,hu,
      smul_zero,zero_sub,hessian_mulVec_swap,neg_smul]
  have hcol : (Vᵀ*hessian (c • ones-d • g)*V : Mat R).col p =
      (-d) • ((Vᵀ*hessian u) *ᵥ g) := by
    rw [← Matrix.mulVec_single_one _ p, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, hc,
      ← Matrix.mulVec_mulVec, hlin, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have he := congrFun hcol i
  change (Vᵀ*hessian (c • ones-d • g)*V : Mat R) i p = _ at he
  rw [he]
  simp only [Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,hk i _ hi,zero_mul,
    Finset.sum_const_zero,mul_zero]

private theorem conjugate_pencil {R : Type*} [CommRing R] (V A B : Mat R) :
    (V.map (Polynomial.C : R →+* R[X]))ᵀ*pencil A B*V.map (Polynomial.C : R →+* R[X]) =
      pencil (Vᵀ*A*V) (Vᵀ*B*V) := by
  simp only [pencil,Matrix.transpose_map,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.map_mul]

theorem singleton_degree {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (g : Vec R) (b : Fin 4) (hn : quadratic g ≠ 0) :
    (eliminant (alongAxis g (CompactSectionSingletonData.axis b))).natDegree ≤ 6 := by
  let a := CompactSectionSingletonData.axis b
  let cert := CompactSectionSingletonData.certificate b
  let f : ℤ →+* R := Int.castRingHom R
  let V := cert.V.map f
  let u : Vec R := direction a
  let J : Mat R := hessian ones
  let B : Mat R := hessian u
  let q := polar g u g
  let m := cubic g
  let d : R := 3*quadratic g
  let v := m • (ones : Vec R)-d • g
  let w := (3*q) • (ones : Vec R)-d • u
  let G := alongAxis g a
  let F := Vᵀ*hessian v*V
  let H := Vᵀ*hessian w*V
  have hj : f ∘ (ones : Vec ℤ) = (ones : Vec R) := by funext i; simp [ones]
  have hu : f ∘ (direction a : Vec ℤ) = u := by
    funext i
    exact map_intCast f _
  have hJu : J *ᵥ u = 0 := by
    have he := congrArg (fun s : Vec ℤ => f ∘ s) cert.height_annihilates_axis
    have hz : (f ∘ (0 : Vec ℤ)) = (0 : Vec R) := by
      funext i
      exact map_zero f
    rw [show f ∘ (hessian ones *ᵥ (direction a : Vec ℤ)) =
      (hessian (ones : Vec ℤ)).map f *ᵥ (f ∘ direction a) from funext (f.map_mulVec _ _),
      SpectralEliminant.map_hessian,hj,hu,hz] at he
    exact he
  have hJk (i j : Fin 14) (hj' : j.val < 6) : (J*V) i j = 0 := by
    have he := map_kernel (hessian ones) cert.V f cert.height_kernel i j hj'
    simpa only [J,V,SpectralEliminant.map_hessian,hj] using he
  have hBk (i j : Fin 14) (hj' : j.val < 6) : (B*V) i j = 0 := by
    have he := map_kernel (hessian (direction a)) cert.V f cert.axis_kernel i j hj'
    simpa only [B,V,SpectralEliminant.map_hessian,hu] using he
  have hcol0 : V.col 0 = u := by
    funext i
    change f (cert.V i 0) = direction a i
    rw [show cert.V i 0 = direction a i from congrFun cert.axis_column i]
    exact map_intCast f _
  have hcol1 : V.col 1 = (ones : Vec R) := by
    funext i
    change f (cert.V i 1) = 1
    rw [show cert.V i 1 = 1 from congrFun cert.unit_column i, map_one]
  have hcoef : hessian w = (3*q) • J-d • B := by
    simp only [w,J,B,hessian_sub,hessian_smul]
  have hWk (i j : Fin 14) (hj' : j.val < 6) : (hessian w*V) i j = 0 := by
    rw [hcoef]
    exact combination_kernel J B V (3*q) d hJk hBk i j hj'
  have hr (i j : Fin 14) (hi : i.val < 6) : H i j = 0 := by
    have hx (k : Fin 14) := left_from_right _ _ (hessian_transpose w) hWk i k hi
    change ((Vᵀ*hessian w)*V) i j = 0
    rw [Matrix.mul_apply]
    simp only [hx,zero_mul,Finset.sum_const_zero]
  have hc (i j : Fin 14) (hj' : j = 0 ∨ j = 1) : H i j = 0 := by
    have hlt : j.val < 6 := by rcases hj' with rfl | rfl <;> decide
    change (Vᵀ*hessian w*V) i j = 0
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp only [hWk _ j hlt,mul_zero,Finset.sum_const_zero]
  have hz (i j : Fin 14) (hi : i.val < 6) (hj' : j = 0 ∨ j = 1) : F i j = 0 := by
    rcases hj' with rfl | rfl
    · exact constant_column V g u m d 0 hcol0 hJu
        (fun i j hi => left_from_right _ _ (hessian_transpose u) hBk i j hi) i hi
    · exact constant_column V g ones m d 1 hcol1 (hessian_ones_mulVec_ones (K := R))
        (fun i j hi => left_from_right _ _ (hessian_transpose ones) hJk i j hi) i hi
  have hp : (pencil F H).det.natDegree ≤ 6 := pencil_degree F H hr hc hz
  have hku : polar g ones u = 0 := by
    change g ⬝ᵥ (J *ᵥ u) = 0
    rw [hJu,dotProduct_zero]
  have hK : quadratic G = C (quadratic g) := by
    have h := (height_coefficients g a).1
    change quadratic G = C (quadratic g)+X*C (2*polar g ones u) at h
    rw [hku,mul_zero,map_zero,mul_zero,add_zero] at h
    exact h
  have hC : cubic G = C m+X*C (3*q) := by
    have h := (height_coefficients g a).2
    change cubic G = C m+3*X*C q at h
    rw [h,map_mul,map_ofNat]
    ring
  have hcenter : CompactSectionRingOps.center G =
      ((Polynomial.C : R →+* R[X]) ∘ v) + (X : R[X]) • ((Polynomial.C : R →+* R[X]) ∘ w) := by
    unfold CompactSectionRingOps.center
    rw [hK,hC]
    funext i
    simp only [v,w,d,u,G,alongAxis,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,
      ones,smul_eq_mul,map_sub,map_mul,map_ofNat,mul_one]
    ring
  have hclear : CompactSectionRingOps.cleared G = pencil (hessian v) (hessian w) := by
    change CompactSectionRingOps.cleared G =
      (hessian v).map (Polynomial.C : R →+* R[X]) + (X : R[X]) • (hessian w).map (Polynomial.C : R →+* R[X])
    rw [CompactSectionRingOps.cleared_eq,hcenter,hessian_add,hessian_smul,
      ← SpectralEliminant.map_hessian,← SpectralEliminant.map_hessian]
  have hdetV : (V.map (Polynomial.C : R →+* R[X])).det^2 = 1 := by
    have hf : V.det^2 = 1 := by
      simpa only [map_pow,map_one,RingHom.map_det,RingHom.mapMatrix_apply,V] using congrArg f cert.determinant
    simpa only [map_pow,map_one,RingHom.map_det,RingHom.mapMatrix_apply] using
      congrArg (Polynomial.C : R →+* R[X]) hf
  have hconj : pencil F H =
      (V.map (Polynomial.C : R →+* R[X]))ᵀ * CompactSectionRingOps.cleared G *
        V.map (Polynomial.C : R →+* R[X]) := by
    rw [hclear,conjugate_pencil]
  have hdet : (pencil F H).det = (CompactSectionRingOps.cleared G).det :=
    det_conjugation _ _ _ hconj hdetV
  have hbound : (CompactSectionRingOps.cleared G).det.natDegree ≤ 6 :=
    (congrArg Polynomial.natDegree hdet) ▸ hp
  change (eliminant G).natDegree ≤ 6
  exact CompactSectionRingOps.degree_le_cleared G 6 (fun h => Polynomial.C_ne_zero.mpr hn (hK ▸ h)) hbound

/-- The actual matching section uses degree four on block axes and six on singleton axes. -/
theorem eliminant_degreeOf {s : ℕ} (axes : Fin s → Fin 13) (a : Fin s) :
    MvPolynomial.degreeOf a
      (eliminant (SpectralCoefficientBound.sectionGap axes)) ≤
        CompactSectionDegreeOf.degree (axes a) := by
  apply CompactSectionDegreeOf.eliminant_degreeOf_of_line_bound
  intro g hK
  by_cases h : (axes a).val < 3 ∨ 7 ≤ (axes a).val
  · rw [CompactSectionDegreeOf.degree, if_pos h]
    exact CompactSectionDegree.eliminant_natDegree_le_four g (axes a) h
  · rw [CompactSectionDegreeOf.degree, if_neg h]
    obtain ⟨b, hb⟩ := CompactSectionSingletonData.axis_exists (axes a) h
    rw [← hb]
    exact singleton_degree g b hK

/-- The uniform sextic cap follows from the same checked row and column supports. -/
theorem eliminant_degreeOf_le_six {s : ℕ} (axes : Fin s → Fin 13) (a : Fin s) :
    MvPolynomial.degreeOf a (eliminant (SpectralCoefficientBound.sectionGap axes)) ≤ 6 :=
  (eliminant_degreeOf axes a).trans (by unfold CompactSectionDegreeOf.degree; split <;> decide)

end OMA.MDO4.CompactSectionSingleton
