import MDO4.ContactContinuation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Approximation of a possibly multiple root and of a specified affine
curve point by fibers over good parameters. -/

namespace OMA.MDO4.RootDensity

open scoped Topology
open Set Filter Metric ContactContinuation

private theorem distance_product (roots : Multiset ℂ) (z : ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ r ∈ roots, ε ≤ ‖z-r‖) :
    ε^roots.card ≤ ‖(roots.map (z-·)).prod‖ := by
  induction roots using Multiset.induction_on with
  | empty => simp
  | cons r roots ih =>
    simp only [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,norm_mul,pow_succ']
    exact mul_le_mul (h _ (by simp)) (ih (fun s hs => h s (Multiset.mem_cons_of_mem hs)))
      (pow_nonneg hε _) (norm_nonneg _)

/-- A root of a monic polynomial with polynomial coefficients persists
nearby over every sufficiently close parameter, including at a multiple root. -/
theorem eventually_nearby_root (P : Polynomial (Polynomial ℂ)) (hP : P.Monic)
    {t₀ z₀ : ℂ} (hroot : (t₀,z₀) ∈ rootLocus P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, ∃ z, (t,z) ∈ rootLocus P ∧ dist z₀ z < ε := by
  have hc : Continuous (fun t => (specializePolynomial P t).eval z₀) := by
    simp_rw [specializePolynomial,Polynomial.eval_map,Polynomial.eval₂_eq_sum_range,
      Polynomial.coe_evalRingHom]
    have hcoeff (i : ℕ) : Continuous (fun t => (P.coeff i).eval t) := (P.coeff i).continuous
    fun_prop (disch := exact hcoeff _)
  have h0 : (specializePolynomial P t₀).eval z₀ = 0 := hroot
  have small := (hc.norm.tendsto t₀).eventually_lt_const
    (show ‖(specializePolynomial P t₀).eval z₀‖ < ε^P.natDegree by rw [h0,norm_zero]; positivity)
  filter_upwards [small] with t ht
  let f := specializePolynomial P t
  have hm : f.Monic := hP.map _
  have hd : f.natDegree = P.natDegree := hP.natDegree_map _
  have hc' : f.roots.card = P.natDegree :=
    (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits f)).trans hd
  by_contra! hn
  have hall (r : ℂ) (hr : r ∈ f.roots) : ε ≤ ‖z₀-r‖ :=
    by simpa only [dist_eq_norm_sub] using hn r ((Polynomial.mem_roots hm.ne_zero).mp hr)
  have h := distance_product _ _ _ hε.le hall
  rw [hc',← (IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hm] at h
  exact (not_lt_of_ge h) ht

/-- The fibers above a dense subset of the base are dense in the entire
monic root locus. -/
theorem mem_closure_good_roots (P : Polynomial (Polynomial ℂ)) (hP : P.Monic)
    (G : Set ℂ) (hG : Dense G) (q : ℂ × ℂ) (hq : q ∈ rootLocus P) :
    q ∈ closure {w ∈ rootLocus P | w.1 ∈ G} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have ht : ∀ᶠ t in 𝓝 q.1, dist q.1 t < ε := by
    filter_upwards [Metric.ball_mem_nhds q.1 hε] with t ht
    exact (dist_comm _ _).trans_lt (Metric.mem_ball.mp ht)
  have freq := mem_closure_iff_frequently.mp (hG q.1)
  have meet := freq.and_eventually (ht.and (eventually_nearby_root P hP (q.eta ▸ hq) hε))
  obtain ⟨t,hgood,ht,⟨z,hz,he⟩⟩ := meet.exists
  exact ⟨(t,z),⟨hz,hgood⟩,by simpa [Prod.dist_eq] using And.intro ht he⟩

/-- Monic equations for each affine coordinate make the parameter map
proper on a closed affine set. -/
theorem proper_of_monic_coordinates {I : Type*} (V : Set (I → ℂ)) (hV : IsClosed V)
    (T : (I → ℂ) → ℂ) (hT : Continuous T) (P : I → Polynomial (Polynomial ℂ))
    (hP : ∀ i, (P i).Monic) (hroot : ∀ x ∈ V, ∀ i, (T x,x i) ∈ rootLocus (P i)) :
    IsProperMap (fun x : V => T x.val) := by
  refine isProperMap_iff_isCompact_preimage.mpr
    ⟨hT.comp continuous_subtype_val,fun {B} hB => ?_⟩
  let K i := (fun u : rootLocus (P i) => u.val.2) '' (rootProjection (P i) ⁻¹' B)
  have hk (i) : IsCompact (K i) :=
    ((isProperMap_rootProjection (P i) (hP i)).isCompact_preimage hB).image
      (continuous_snd.comp continuous_subtype_val)
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : Subtype.val '' ((fun x : V => T x.val) ⁻¹' B) = V ∩ T ⁻¹' B := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.2,hy⟩
    · rintro ⟨hx,hb⟩
      exact ⟨⟨x,hx⟩,hb,rfl⟩
  rw [he]
  apply (isCompact_pi_infinite hk).of_isClosed_subset (hV.inter (hB.isClosed.preimage hT))
  intro x hx i
  exact ⟨⟨(T x,x i),hroot x hx.1 i⟩,hx.2,rfl⟩

/-- A fiber of finitely many integral coordinates has finitely many points. -/
theorem finite_fiber_of_monic_coordinates {I : Type*} [Finite I] (V : Set (I → ℂ))
    (T : (I → ℂ) → ℂ) (P : I → Polynomial (Polynomial ℂ)) (hP : ∀ i, (P i).Monic)
    (hroot : ∀ x ∈ V, ∀ i, (T x,x i) ∈ rootLocus (P i)) (t : ℂ) :
    {x ∈ V | T x = t}.Finite := by
  let R i := specializePolynomial (P i) t
  have hf (i) : {z : ℂ | (R i).eval z = 0}.Finite :=
    Polynomial.finite_setOfPred_isRoot ((hP i).map (Polynomial.evalRingHom t)).ne_zero
  apply (Set.Finite.pi' hf).subset
  intro x hx i
  have hh := hroot x hx.1 i
  change (specializePolynomial (P i) (T x)).eval (x i) = 0 at hh
  change (specializePolynomial (P i) t).eval (x i) = 0
  rwa [hx.2] at hh

/-- A linear polynomial separates one given point from every other member
of a specified finite affine fiber. -/
theorem exists_separating_coordinate {n : ℕ} (B : Set (Fin n → ℂ)) (hB : B.Finite)
    (p : Fin n → ℂ) :
    ∃ u : MvPolynomial (Fin n) ℂ, ∀ x ∈ B,
      MvPolynomial.aeval x u = MvPolynomial.aeval p u → x = p := by
  classical
  let code (x : Fin n → ℂ) := ∑ i : Fin n, Polynomial.monomial (i : ℕ) (x i)
  have hcoeff (x : Fin n → ℂ) (j : Fin n) : (code x).coeff j = x j := by
    simp [code,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Fin.val_inj]
  have hcode : Function.Injective code := fun x y he => funext fun i =>
    (hcoeff x i).symm.trans ((congrArg (fun q : Polynomial ℂ => q.coeff i) he).trans (hcoeff y i))
  let B' := B \ {p}
  have hr (x : Fin n → ℂ) (hx : x ∈ B') :
      {a | (code x-code p).eval a = 0}.Finite :=
    Polynomial.finite_setOfPred_isRoot (sub_ne_zero.mpr (hcode.ne hx.2))
  obtain ⟨a,ha⟩ := ((hB.sdiff (t := {p})).biUnion hr).exists_notMem
  let u : MvPolynomial (Fin n) ℂ := ∑ i : Fin n, MvPolynomial.C (a^(i : ℕ))*MvPolynomial.X i
  have heval (x : Fin n → ℂ) : MvPolynomial.aeval x u = (code x).eval a := by
    simp [u,code,Polynomial.eval_finsetSum,Polynomial.eval_monomial,mul_comm]
  refine ⟨u,?_⟩
  intro x hx he
  by_contra hn
  apply ha
  exact mem_iUnion₂.mpr ⟨x,⟨hx,hn⟩,by simpa [Polynomial.eval_sub,← heval] using sub_eq_zero.mpr he⟩

/-- A proper affine parameter and a coordinate separating the starting
fiber lift nearby good roots of a monic plane model back to that point. -/
theorem affine_mem_closure_good {X : Type*} [TopologicalSpace X]
    (t u : X → ℂ) (ht : IsProperMap t) (hu : Continuous u) (x₀ : X)
    (P : Polynomial (Polynomial ℂ)) (hP : P.Monic) (hroot : (t x₀,u x₀) ∈ rootLocus P)
    (G : Set ℂ) (hG : Dense G)
    (hsurj : ∀ q ∈ rootLocus P, q.1 ∈ G → ∃ x, t x = q.1 ∧ u x = q.2)
    (hsep : ∀ x, t x = t x₀ → u x = u x₀ → x = x₀) :
    x₀ ∈ closure (t ⁻¹' G) := by
  let F (x : X) := (t x,u x)
  have hF : IsProperMap F := isProperMap_of_comp_of_t2 (ht.continuous.prodMk hu) continuous_fst ht
  have himage : {q ∈ rootLocus P | q.1 ∈ G} ⊆ F '' closure (t ⁻¹' G) := by
    intro q hq
    obtain ⟨x,he,he'⟩ := hsurj q hq.1 hq.2
    exact ⟨x,subset_closure (show t x ∈ G from he ▸ hq.2),Prod.ext he he'⟩
  have hmem := closure_minimal himage (hF.isClosedMap _ isClosed_closure)
    (mem_closure_good_roots P hP G hG _ hroot)
  obtain ⟨x,hx,he⟩ := hmem
  exact hsep x (congrArg Prod.fst he) (congrArg Prod.snd he) ▸ hx

end OMA.MDO4.RootDensity
