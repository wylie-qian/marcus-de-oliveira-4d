import MDO4.RootDensity
import MDO4.AffinePlaneImage

/-! Density at every finite point of a complex affine curve of the
complement of a proper polynomial zero set. -/

namespace OMA.MDO4.AffineCurveDensity

open scoped Topology
open Set MvPolynomial RootDensity ContactContinuation

variable {n : ℕ}
private abbrev Poly := MvPolynomial (Fin n) ℂ

private theorem continuous_evaluation (f : Poly (n := n)) :
    Continuous (fun x : Fin n → ℂ => aeval x f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp; exact continuous_const
  | add f g hf hg => simpa only [map_add,Pi.add_def] using hf.add hg
  | mul_X f i hf => simpa only [map_mul,aeval_X,Pi.mul_def] using hf.mul (continuous_apply i)

private theorem closed_variety (Q : Ideal (Poly (n := n))) : IsClosed (zeroLocus ℂ Q) := by
  have he : zeroLocus ℂ Q = ⋂ f : Q, {y : Fin n → ℂ | aeval y f.val = 0} := by
    ext y
    simp only [mem_iInter,mem_ofPred_eq,Subtype.forall]
    rfl
  rw [he]
  exact isClosed_iInter fun f => isClosed_eq (continuous_evaluation _) continuous_const

private theorem exists_noether_parameter (Q : Ideal (Poly (n := n))) [Q.IsPrime]
    (hQ : ringKrullDim (Poly ⧸ Q) = 1) :
    ∃ g : Polynomial ℂ →ₐ[ℂ] (Poly ⧸ Q), Function.Injective g ∧ g.Finite := by
  let A := Poly ⧸ Q
  obtain ⟨d,g,hginj,hgfin⟩ := exists_finite_inj_algHom_of_fg ℂ A
  let R := MvPolynomial (Fin d) ℂ
  let _ : Algebra R A := g.toRingHom.toAlgebra
  have : Module.Finite R A := RingHom.finite_algebraMap.mpr hgfin
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hginj
  obtain ⟨M,hM⟩ := Ideal.exists_maximal A
  let J := M.comap (algebraMap R A)
  have hJ : J.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M
  have : M.LiesOver J := ⟨rfl⟩
  obtain ⟨y,hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hJ
  have hdM : (d : ℕ∞) ≤ M.height := by
    have hh : (d : ℕ∞) ≤ J.height := hy ▸ ContactContinuation.point_height_ge y
    exact hh.trans (by rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown J M]; exact le_self_add)
  have hu : ((d : ℕ∞) : WithBot ℕ∞) ≤ 1 :=
    (WithBot.coe_le_coe.mpr hdM).trans ((Ideal.height_le_ringKrullDim_of_isPrime (I := M)).trans hQ.le)
  have hd : d ≤ 1 := by exact_mod_cast hu
  have hdim : ringKrullDim A ≤ ringKrullDim R := by
    apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R A))
    intro I J h
    exact Ideal.IsIntegral.comap_lt_comap (R := R) (show I.asIdeal < J.asIdeal from h)
  have hpos : d ≠ 0 := by
    intro hz
    have hb := hQ.ge.trans hdim
    exact (not_le_of_gt (zero_lt_one : (0 : WithBot ℕ∞) < 1))
      (by simpa [R,hz] using hb)
  have heq : d = 1 := by omega
  subst d
  let e := (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm
  exact ⟨g.comp e.toAlgHom,hginj.comp e.injective,
    hgfin.comp (RingHom.Finite.of_surjective e.toRingHom e.surjective)⟩

/-- Density along a supplied finite injective parameter on the affine curve. -/
theorem good_points_dense_curve_of_parameter (Q : Ideal (Poly (n := n))) [Q.IsPrime]
    (hQ : ringKrullDim (Poly ⧸ Q) = 1)
    (g : Polynomial ℂ →ₐ[ℂ] (Poly ⧸ Q)) (hginj : Function.Injective g) (hgfin : g.Finite)
    (f : Poly) (hf : f ∉ Q)
    (p : Fin n → ℂ) (hp : p ∈ zeroLocus ℂ Q) :
    p ∈ closure {x ∈ zeroLocus ℂ Q | aeval x f ≠ 0} := by
  classical
  let A := Poly ⧸ Q
  let π := Ideal.Quotient.mk Q
  obtain ⟨T,hT⟩ := (Ideal.Quotient.mk_surjective (I := Q)) (g Polynomial.X)
  let V := zeroLocus ℂ Q
  let t (x : Fin n → ℂ) := aeval x T
  have models (u : Poly) := AffinePlaneImage.exists_monic_plane_image Q g hginj hgfin T u hT.symm
  choose P hP hker hmodel using models
  let polys (i : Fin n) := P (X i)
  have coords (x : Fin n → ℂ) (hx : x ∈ V) (i : Fin n) : (t x,x i) ∈ rootLocus (polys i) :=
    (hmodel (X i) _ _).mpr ⟨x,hx,rfl,aeval_X _ _⟩
  have hproper := proper_of_monic_coordinates V (closed_variety Q) t (continuous_evaluation T)
    polys (fun i => hP (X i)) coords
  have hfinite := finite_fiber_of_monic_coordinates V t polys (fun i => hP (X i)) coords (t p)
  obtain ⟨u,hsep⟩ := exists_separating_coordinate _ hfinite p
  have hf' : π f ≠ 0 := fun hz => hf (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  obtain ⟨b,hb,y,hy⟩ := exists_parameter_multiple_of_ne_zero Q hQ.le g (π f) hf'
  let G := {s : ℂ | b.eval s ≠ 0}
  have hG : Dense G := (Polynomial.finite_setOfPred_isRoot hb).countable.dense_compl ℂ
  let p' : V := ⟨p,hp⟩
  let t' (x : V) := t x.val
  let u' (x : V) := aeval x.val u
  have hnear := affine_mem_closure_good t' u' hproper ((continuous_evaluation u).comp continuous_subtype_val)
    p' (P u) (hP u) ((hmodel u _ _).mpr ⟨p,hp,rfl,rfl⟩) G hG
    (fun q hq _ => by
      obtain ⟨x,hx,ht,hu⟩ := (hmodel u _ _).mp hq
      exact ⟨⟨x,hx⟩,ht,hu⟩)
    (fun x ht hu => Subtype.ext (hsep _ ⟨x.2,ht⟩ hu))
  have hgood : (Subtype.val : V → (Fin n → ℂ)) '' (t' ⁻¹' G) ⊆ {x ∈ V | aeval x f ≠ 0} := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨x.2,?_⟩
    intro hv
    let μ : A →+* ℂ := Ideal.Quotient.lift Q (aeval x.val).toRingHom
      (fun z hz => (mem_zeroLocus_iff.mp x.2) z hz)
    have hμ (z : Poly) : μ (π z) = aeval x.val z := Ideal.Quotient.lift_mk _ _ _
    have he : μ.comp g.toRingHom = Polynomial.evalRingHom (t' x) := by
      apply Polynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe]
        rw [show g (Polynomial.C c) = π (C c) from g.commutes c,hμ]
        simp
      · change μ (g Polynomial.X) = _
        rw [← hT,hμ]
        simp [t',t]
    have hz : μ (g b) = 0 := by rw [hy,map_mul,hμ,hv,zero_mul]
    have he' := DFunLike.congr_fun he b
    exact hx (he'.symm.trans hz)
  exact (closure_mono hgood) (mem_closure_image continuous_subtype_val.continuousAt hnear)

/-- Every point of an affine complex curve is an ordinary topological
limit of points where a nonzero element of its coordinate ring stays nonzero. -/
theorem good_points_dense_curve (Q : Ideal (Poly (n := n))) [Q.IsPrime]
    (hQ : ringKrullDim (Poly ⧸ Q) = 1) (f : Poly) (hf : f ∉ Q)
    (p : Fin n → ℂ) (hp : p ∈ zeroLocus ℂ Q) :
    p ∈ closure {x ∈ zeroLocus ℂ Q | aeval x f ≠ 0} := by
  obtain ⟨g,hginj,hgfin⟩ := exists_noether_parameter Q hQ
  exact good_points_dense_curve_of_parameter Q hQ g hginj hgfin f hf p hp

end OMA.MDO4.AffineCurveDensity
