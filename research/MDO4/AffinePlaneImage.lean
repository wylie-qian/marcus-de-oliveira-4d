import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.IsIntegral

/-! Every root of a monic plane equation from a finite affine parameter lifts to a point. -/
namespace OMA.MDO4.AffinePlaneImage

open MvPolynomial

variable {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]

private theorem affine_point_of_maximal (Q : Ideal (MvPolynomial σ K))
    (N : Ideal (MvPolynomial σ K ⧸ Q)) (hN : N.IsMaximal) :
    ∃ x ∈ zeroLocus K Q, ∀ p : MvPolynomial σ K,
      Ideal.Quotient.mk Q p ∈ N ↔ aeval x p = 0 := by
  let J := N.comap (Ideal.Quotient.mk Q)
  have : N.IsMaximal := hN
  have hJ : J.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hJ
  have hmem (p : MvPolynomial σ K) : Ideal.Quotient.mk Q p ∈ N ↔ aeval x p = 0 := by
    change p ∈ J ↔ _
    rw [hx, mem_vanishingIdeal_singleton_iff]
  refine ⟨x, ?_, hmem⟩
  intro p hp
  apply (hmem p).mp
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
  exact N.zero_mem

/-- For a finite injective affine parameter, the minimal polynomial of a second
coordinate gives the entire plane image, including roots over exceptional fibers. -/
theorem exists_monic_plane_image (Q : Ideal (MvPolynomial σ K)) [Q.IsPrime]
    (g : Polynomial K →ₐ[K] (MvPolynomial σ K ⧸ Q)) (hg : Function.Injective g) (hfin : g.Finite)
    (T u : MvPolynomial σ K) (hT : g Polynomial.X = Ideal.Quotient.mk Q T) :
    ∃ P : Polynomial (Polynomial K), P.Monic ∧
      (∀ p, Polynomial.eval₂ g.toRingHom (Ideal.Quotient.mk Q u) p = 0 ↔ P ∣ p) ∧
      ∀ t z : K, (P.map (Polynomial.evalRingHom t)).eval z = 0 ↔
        ∃ x ∈ zeroLocus K Q, aeval x T = t ∧ aeval x u = z := by
  let R := Polynomial K
  let A := MvPolynomial σ K ⧸ Q
  let π : MvPolynomial σ K →+* A := Ideal.Quotient.mk Q
  let _ : Algebra R A := g.toRingHom.toAlgebra
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hg
  have hgi : g.toRingHom.IsIntegral := RingHom.Finite.to_isIntegral hfin
  have hcoeff (c : K) : g (Polynomial.C c) = π (C c) := g.commutes c
  let a := π u
  let P := minpoly R a
  let e := Polynomial.eval₂RingHom g.toRingHom a
  have ha : IsIntegral R a := hgi a
  have hmin (p : Polynomial R) : e p = 0 ↔ P ∣ p := minpoly.isIntegrallyClosed_dvd_iff ha p
  have heC : e.comp Polynomial.C = g.toRingHom := by
    exact RingHom.ext fun c => by simp [e]
  have hei : e.IsIntegral := RingHom.IsIntegral.tower_top Polynomial.C e (heC.symm ▸ hgi)
  refine ⟨P, minpoly.monic ha, hmin, fun t z => ?_⟩
  let ρ := Polynomial.eval₂RingHom (Polynomial.evalRingHom t) z
  rw [Polynomial.eval_map]
  change ρ P = 0 ↔ _
  constructor
  · intro hroot
    have hsurj : Function.Surjective ρ := by
      intro c
      exact ⟨Polynomial.C (Polynomial.C c), by simp [ρ]⟩
    let M := RingHom.ker ρ
    have : M.IsMaximal := RingHom.ker_isMaximal_of_surjective ρ hsurj
    have hker : RingHom.ker e ≤ M := by
      intro p hp
      obtain ⟨q, rfl⟩ := (hmin p).mp (RingHom.mem_ker.mp hp)
      change ρ (P*q) = 0
      rw [map_mul, hroot, zero_mul]
    let _ : Algebra (Polynomial R) A := e.toAlgebra
    have : Algebra.IsIntegral (Polynomial R) A := ⟨hei⟩
    obtain ⟨N, hN, hNM⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) M hker
    change N.comap e = M at hNM
    obtain ⟨x, hx, hmem⟩ := affine_point_of_maximal Q N hN
    have htM : Polynomial.C (Polynomial.X - Polynomial.C t : R) ∈ M := by
      change ρ _ = 0
      simp [ρ]
    have hzM : (Polynomial.X - Polynomial.C (Polynomial.C z) : Polynomial R) ∈ M := by
      change ρ _ = 0
      simp [ρ]
    have htN : π (T - C t) ∈ N := by
      have ht : Polynomial.C (Polynomial.X - Polynomial.C t : R) ∈ N.comap e := hNM.symm ▸ htM
      change e _ ∈ N at ht
      simpa [e, hT, hcoeff, map_sub] using ht
    have hzN : π (u - C z) ∈ N := by
      have hz : (Polynomial.X - Polynomial.C (Polynomial.C z) : Polynomial R) ∈ N.comap e :=
        hNM.symm ▸ hzM
      change e _ ∈ N at hz
      simpa [e, a, hcoeff, map_sub] using hz
    exact ⟨x, hx, sub_eq_zero.mp (by simpa using (hmem _).mp htN),
      sub_eq_zero.mp (by simpa using (hmem _).mp hzN)⟩
  · rintro ⟨x, hx, ht, hz⟩
    let φ : A →+* K := Ideal.Quotient.lift Q (aeval x).toRingHom (mem_zeroLocus_iff.mp hx)
    have hφ (p : MvPolynomial σ K) : φ (π p) = aeval x p := Ideal.Quotient.lift_mk _ _ _
    have hφg : φ.comp g.toRingHom = Polynomial.evalRingHom t := by
      apply Polynomial.ringHom_ext
      · intro c
        change φ (g (Polynomial.C c)) = _
        simp [hcoeff, hφ]
      · change φ (g Polynomial.X) = _
        rw [hT]
        change φ (π T) = _
        simpa [hφ] using ht
    have hφu : φ a = z := (hφ u).trans hz
    have hroot := congrArg φ ((hmin P).mpr dvd_rfl)
    change φ (P.eval₂ g.toRingHom a) = φ 0 at hroot
    rw [map_zero, Polynomial.hom_eval₂, hφg, hφu] at hroot
    exact hroot

end OMA.MDO4.AffinePlaneImage
