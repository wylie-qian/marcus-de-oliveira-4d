import MDO4.AffineCurveDensity
import MDO4.ContactGrowth
import MDO4.ContactContinuation

/-! Contact growth along an affine curve in the six-parameter spectral chart. -/

namespace OMA.MDO4.CurveContactGrowth

open ContactContinuation ContactGrowth MvPolynomial ProductCone Set
open scoped ContDiff Topology

private theorem continuous_eval (g : Poly) : Continuous fun x : Params => aeval x g := by
  induction g using MvPolynomial.induction_on with
  | C k => simpa only [aeval_C, Algebra.algebraMap_self_apply] using
      (continuous_const : Continuous fun _ : Params => k)
  | add f g hf hg => simpa only [map_add, Pi.add_def] using hf.add hg
  | mul_X g i hg => simpa only [map_mul, aeval_X, Pi.mul_def] using hg.mul (continuous_apply i)

private theorem nonconstant_pullback {Q : Ideal Poly} [Q.IsPrime] (f : Poly)
    (hf : ∀ t : ℂ, f - C t ∉ Q) (d : Polynomial ℂ) (hd : d ≠ 0) :
    Polynomial.aeval f d ∉ Q := by
  intro h
  have hmk := Ideal.Quotient.eq_zero_iff_mem.mpr h
  change (Ideal.Quotient.mkₐ ℂ Q) (Polynomial.aeval f d) = 0 at hmk
  rw [← Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℂ Q)] at hmk
  exact hd ((injective_iff_map_eq_zero _).mp (injective_parameter_of_nonconstant Q f hf) _ hmk)

private theorem nearby_good_point {Q : Ideal Poly} [Q.IsPrime] (hQ : ringKrullDim (Poly ⧸ Q) = 1)
    (parameter : Polynomial ℂ →ₐ[ℂ] (Poly ⧸ Q))
    (param_inj : Function.Injective parameter) (param_fin : parameter.Finite)
    {U : unitary Mat} {p : Perm} {x : Params} (hx : x ∈ zeroLocus ℂ Q)
    (hmax : ∀ s, height p s x ≤ 0) (hpos : 0 < (aeval x (excess U p)).re)
    (g : Poly) (hg : g ∉ Q) :
    ∃ y ∈ zeroLocus ℂ Q, aeval y g ≠ 0 ∧ 0 < (aeval y (excess U p)).re ∧
      ∀ s ∉ contacts p x, height p s y < 0 := by
  classical
  let W : Set Params := {y | 0 < (aeval y (excess U p)).re} ∩
    ⋂ s : {s : Perm // s ∉ contacts p x}, {y | height p s.val y < 0}
  have hW : IsOpen W := (isOpen_lt continuous_const
    (Complex.continuous_re.comp (continuous_eval (excess U p)))).inter
      (isOpen_iInter_of_finite fun s => isOpen_lt
        (Complex.continuous_re.comp (continuous_eval (centered p s.val))) continuous_const)
  have hxW : x ∈ W := ⟨hpos, mem_iInter.mpr fun s =>
    lt_of_le_of_ne (hmax s.val) (fun h => s.property ((mem_contacts _ _ _).mpr h))⟩
  obtain ⟨y, ⟨hyW, hyQ, hyg⟩⟩ :=
    mem_closure_iff.mp (AffineCurveDensity.good_points_dense_curve_of_parameter Q hQ
      parameter param_inj param_fin g hg x hx) W hW hxW
  exact ⟨y, hyQ, hyg, hyW.1, fun s hs => mem_iInter.mp hyW.2 ⟨s, hs⟩⟩

private theorem gain_on_curve {Q : Ideal Poly} [Q.IsPrime] (hQ : ringKrullDim (Poly ⧸ Q) = 1)
    (parameter : Polynomial ℂ →ₐ[ℂ] (Poly ⧸ Q))
    (param_inj : Function.Injective parameter) (param_fin : parameter.Finite)
    (U : unitary Mat) (p : Perm) (x : Params) (hx : x ∈ zeroLocus ℂ Q)
    (hmax : ∀ s, height p s x ≤ 0) (hpos : 0 < (aeval x (excess U p)).re)
    (hfixed : ∀ y ∈ zeroLocus ℂ Q, ∀ s ∈ contacts p x, height p s y = 0)
    (f : Poly) (hf : ∀ t : ℂ, f - C t ∉ Q)
    (hmode : f = excess U p ∨ ∃ s, f = centered p s ∧
      ∀ y ∈ zeroLocus ℂ Q, aeval y (excess U p) = aeval x (excess U p)) :
    ∃ y, (∀ s, height p s y ≤ 0) ∧ 0 < (aeval y (excess U p)).re ∧
      contacts p x ⊂ contacts p y := by
  classical
  obtain ⟨a, P, d, N, hP, hsep, hd, hforward, hback⟩ :=
    exists_plane_model_of_curve Q hQ.le f hf
  obtain ⟨g, hg, hgsimple⟩ := exists_simple_parameters_of_separable P hsep
  let D := d * g
  have hD : D ≠ 0 := mul_ne_zero hd hg
  let S : Set ℂ := {t | D.eval t = 0}
  have hS : S.Finite := Polynomial.finite_setOfPred_isRoot hD
  let V : Set ℂ := (if f = excess U p then HalfPlanePick.right else univ) \ S
  have hVpath : IsPathConnected V := by
    by_cases h : f = excess U p
    · simpa [V, h, HalfPlanePick.right] using isPathConnected_rightHalfPlane_sdiff hS
    · have hrank : 1 < Module.rank ℝ ℂ := by simp
      simpa [V, h, compl_eq_univ_sdiff] using
        Set.Countable.isPathConnected_compl_of_one_lt_rank hrank hS.countable
  have hgood {t : ℂ} (ht : t ∈ V) : d.eval t ≠ 0 ∧ g.eval t ≠ 0 := by
    have h : D.eval t ≠ 0 := ht.2
    rw [show D = d * g from rfl, Polynomial.eval_mul, mul_ne_zero_iff] at h
    exact h
  have hsimple (t : ℂ) (ht : t ∈ V) (z : ℂ) (hz : (specializePolynomial P t).eval z = 0) :
      (specializePolynomial P t).derivative.eval z ≠ 0 :=
    hgsimple t (hgood ht).2 z hz
  let E := rootLocus P
  let π : E → ℂ := rootProjection P
  let T : Set E := π ⁻¹' V
  let recover (e : E) : Params := fun i =>
    (specializePolynomial (N i) e.val.1).eval e.val.2 / d.eval e.val.1
  have hcover : IsCoveringMapOn π V := isCoveringMapOn_rootProjection P hP V hsimple
  have hrec (e : E) (he : e ∈ T) :
      recover e ∈ zeroLocus ℂ Q ∧ aeval (recover e) f = π e :=
    (hback _ _ e.property (hgood he).1).imp_right And.left
  have hrec_cont : ContinuousOn recover T := by
    apply continuousOn_pi.mpr
    intro i
    exact (((contDiff_eval_pair (N i)).continuous.comp continuous_subtype_val).continuousOn).div
      ((d.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousOn)
      (fun e he => (hgood he).1)
  have hDbad : Polynomial.aeval f D ∉ Q := nonconstant_pullback f hf D hD
  obtain ⟨y, hy, hyD, hypos, hyneg⟩ := nearby_good_point hQ parameter param_inj param_fin hx hmax hpos _ hDbad
  have hyt : aeval y f ∈ V := by
    constructor
    · by_cases h : f = excess U p
      · simpa [h, HalfPlanePick.right] using hypos
      · simp [h]
    · rw [← Polynomial.aeval_algHom_apply (aeval y)] at hyD
      exact hyD
  let e₀ : E := ⟨(aeval y f, aeval y a), (hforward y hy).1⟩
  have he₀ : e₀ ∈ T := hyt
  have hrec₀ : recover e₀ = y := by
    ext i
    apply (div_eq_iff (hgood hyt).1).mpr
    simpa [mul_comm, e₀, recover] using (hforward y hy).2 i
  let B := pathComponentIn T e₀
  have hB : B ⊆ T := pathComponentIn_subset
  let Y := recover '' B
  have hY : IsPreconnected Y :=
    (isPathConnected_pathComponentIn he₀).isConnected.isPreconnected.image _ (hrec_cont.mono hB)
  have hyY : y ∈ Y := ⟨e₀, mem_pathComponentIn_self he₀, hrec₀⟩
  have hYQ : Y ⊆ zeroLocus ℂ Q := by
    rintro z ⟨e, he, rfl⟩
    exact (hrec e (hB he)).1
  have hYpos : ∀ z ∈ Y, 0 < (aeval z (excess U p)).re := by
    rintro z ⟨e, he, rfl⟩
    have h := hB he
    rcases hmode with hL | ⟨_, _, hL⟩
    · rw [← hL, (hrec e h).2]
      have heV : π e ∈ V := h
      simpa [V, hL, HalfPlanePick.right] using heV.1
    · rwa [hL (recover e) (hrec e h).1]
  have hy_contact : contacts p y = contacts p x := by
    ext s
    exact ⟨fun hs => by
      by_contra hsx
      exact (ne_of_lt (hyneg s hsx)) ((mem_contacts p s y).mp hs),
      fun hs => (mem_contacts p s y).mpr (hfixed y hy s hs)⟩
  have hYfix (z : Params) (hz : z ∈ Y) (s : Perm) (hs : s ∈ contacts p y) :
      height p s z = 0 := hfixed z (hYQ hz) s (hy_contact ▸ hs)
  obtain ⟨R₀, hR₀⟩ := (hS.image Complex.re).bddAbove
  let R := max R₀ 0
  have hRneg : ∀ t ∈ S, t.re ≤ R := fun t ht =>
    (hR₀ (mem_image_of_mem Complex.re ht)).trans (le_max_left _ _)
  have hRzero : 0 ≤ R := le_max_right _ _
  let W : Set ℂ := {z | R < z.re}
  have hWV : W ⊆ V := by
    intro t ht
    refine ⟨?_, fun htS => (not_lt_of_ge (hRneg t htS)) ht⟩
    by_cases h : f = excess U p
    · simpa [h, HalfPlanePick.right] using hRzero.trans_lt ht
    · simp [h]
  let t₁ : ℂ := (R + 1 : ℝ)
  have ht₁ : t₁ ∈ W := by change R < ((R + 1 : ℝ) : ℂ).re; simp
  obtain ⟨e₁, he₁, he₁B⟩ := exists_joined_of_isPathConnected π hVpath hcover he₀ (hWV ht₁)
  have he₁W : π e₁ ∈ W := he₁ ▸ ht₁
  have hout : ∃ z ∈ Y, ∃ s, 0 < height p s z := by
    rcases hmode with hL | ⟨s, hs, _⟩
    · have hWo : IsOpen W := isOpen_lt continuous_const Complex.continuous_re
      have hWc : Convex ℝ W := convex_halfSpace_gt Complex.reLm.isLinear R
      obtain ⟨ψ, hψ, hψ₁, hψroot⟩ := exists_analytic_branch_of_convex P hP W hWo hWc
        (fun t ht => hsimple t (hWV ht)) e₁.val e₁.property he₁W
      let root (t : ℂ) : E := if ht : t ∈ W then ⟨(t, ψ t), hψroot t ht⟩ else e₁
      have hroot (t : ℂ) (ht : t ∈ W) : (root t).val = (t, ψ t) := by simp [root, ht]
      have hroot₁ : root (π e₁) = e₁ := by
        apply Subtype.ext
        rw [hroot _ he₁W]
        change (e₁.val.1, ψ e₁.val.1) = e₁.val
        rw [hψ₁]
      have hroot_cont : ContinuousOn root W := by
        apply continuousOn_iff_continuous_domRestrict.mpr
        have he : W.domRestrict root = fun t : W => (⟨(t.val, ψ t.val), hψroot t.val t.property⟩ : E) := by
          funext t
          exact dif_pos t.property
        rw [he]
        exact (continuous_subtype_val.prodMk
          (continuousOn_iff_continuous_domRestrict.mp hψ.continuousOn)).subtype_mk _
      have hrootT : MapsTo root W T := by
        intro t ht
        change (root t).val.1 ∈ V
        rw [hroot t ht]
        exact hWV ht
      have hrootB (t : ℂ) (ht : t ∈ W) : root t ∈ B := by
        have hjoin := ((hWc.isPathConnected ⟨t, ht⟩).joinedIn (π e₁) he₁W t ht).map_continuousOn hroot_cont
        rw [hroot₁] at hjoin
        exact he₁B.trans (hjoin.mono (image_subset_iff.mpr hrootT))
      let shift (z : ℂ) := (R : ℂ) + z
      have hshift : MapsTo shift HalfPlanePick.right W := by
        intro z hz
        change R < ((R : ℂ) + z).re
        rw [Complex.add_re, Complex.ofReal_re]
        exact lt_add_of_pos_right _ hz
      let k (z : ℂ) : Params := fun i =>
        (specializePolynomial (N i) (shift z)).eval (ψ (shift z)) / d.eval (shift z)
      have hkD (i : Fin 6) : DifferentiableOn ℂ (fun z => k z i) HalfPlanePick.right := by
        have hdshift : Differentiable ℂ shift := by fun_prop
        have hc : DifferentiableOn ℂ (fun z => (shift z, ψ (shift z))) HalfPlanePick.right :=
          hdshift.differentiableOn.prodMk (hψ.differentiableOn.comp hdshift.differentiableOn hshift)
        exact (((contDiff_eval_pair (N i)).differentiable (by simp)).differentiableOn.comp hc
          (mapsTo_univ _ _)).div (d.differentiable.comp hdshift).differentiableOn
          (fun z hz => (hgood (hWV (hshift hz))).1)
      have hkroot (z : ℂ) (hz : z ∈ HalfPlanePick.right) : k z = recover (root (shift z)) := by
        ext i
        dsimp [k, recover]
        rw [hroot _ (hshift hz)]
      have hkbase (z : ℂ) (hz : z ∈ HalfPlanePick.right) :
          aeval (k z) (excess U p) = (R : ℂ) + z := by
        rw [hkroot z hz, ← hL, (hrec _ (hrootT (hshift hz))).2]
        change (root (shift z)).val.1 = _
        rw [hroot _ (hshift hz)]
      obtain ⟨z, hz, s, hs⟩ := positive_height_on_sheet U p k R hkD hkbase
      exact ⟨k z, ⟨root (shift z), hrootB _ (hshift hz), (hkroot z hz).symm⟩, s, hs⟩
    · refine ⟨recover e₁, ⟨e₁, he₁B, rfl⟩, s, ?_⟩
      rw [height, ← hs, (hrec e₁ he₁B.target_mem).2, he₁]
      change 0 < ((R + 1 : ℝ) : ℂ).re
      rw [Complex.ofReal_re]
      linarith
  obtain ⟨z, hz, s, hs⟩ := hout
  have hs' : s ∉ contacts p y := fun h => (ne_of_gt hs) (hYfix z hz s h)
  obtain ⟨z', _, hmax', hpos', hstrict⟩ := gain_on_preconnected_fiber U p y Y hY hyY
    (fun s => by
      by_cases hs : s ∈ contacts p x
      · exact (hfixed y hy s hs).le
      · exact (hyneg s hs).le)
    hYfix hYpos ⟨z, hz, s, hs', hs.le⟩
  exact ⟨z', hmax', hpos', by simpa only [hy_contact] using hstrict⟩

/-- A strict violation with at most six contacts gains a contact in finite
spectral parameters, with the unitary and retained row order fixed. -/
theorem grow_below_seven (U : unitary Mat) (p : Perm) (x : Params)
    (hmax : ∀ s, height p s x ≤ 0) (hpos : 0 < (aeval x (excess U p)).re)
    (hcard : (contacts p x).card < 7) :
    ∃ y, (∀ s, height p s y ≤ 0) ∧ 0 < (aeval y (excess U p)).re ∧
      contacts p x ⊂ contacts p y := by
  classical
  let S := (contacts p x).erase p
  let e : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  let F (i : Fin S.card) : Poly := centered p (e.symm i).1
  have hp : p ∈ contacts p x := (mem_contacts p p x).mpr (by simp [height, centered])
  have hsize : S.card < 6 := by
    dsimp [S]
    rw [Finset.card_erase_of_mem hp]
    omega
  obtain ⟨P, hP, hPx⟩ := exists_minimal_prime_lt_point F x hsize
  have : P.IsPrime := hP.isPrime
  obtain ⟨Q, hQprime, hPQ, hQx, hQ, parameter, param_inj, param_fin⟩ := exists_curve_prime_lt_point P x hPx
  have hx : x ∈ zeroLocus ℂ Q := fun g hg => (mem_vanishingIdeal_singleton_iff x g).mp (hQx.le hg)
  have hfix (y : Params) (hy : y ∈ zeroLocus ℂ Q) (s : Perm) (hs : s ∈ contacts p x) :
      height p s y = 0 := by
    by_cases he : s = p
    · simp [he, height, centered]
    · let j : S := ⟨s, Finset.mem_erase.mpr ⟨he, hs⟩⟩
      have hj := (mem_zeroLocus_fiberIdeal F x y).mp
        (fun g hg => hy g (hPQ (hP.le hg))) (e j)
      have h' : aeval y (centered p s) = aeval x (centered p s) := by
        simpa [F, j] using hj
      exact (congrArg Complex.re h').trans ((mem_contacts p s x).mp hs)
  by_cases hL : ∃ t : ℂ, excess U p - C t ∈ Q
  · obtain ⟨t, ht⟩ := hL
    have hval (y : Params) (hy : y ∈ zeroLocus ℂ Q) : aeval y (excess U p) = t :=
      sub_eq_zero.mp (by simpa only [map_sub, aeval_C, Algebra.algebraMap_self_apply] using hy _ ht)
    obtain ⟨yc, hyc, hne⟩ := exists_distinct_point_of_prime_lt Q x hQx
    obtain ⟨hc, hfun⟩ := regular_of_failure U p x hmax hpos
    have hd : ∃ s, aeval x (centered p s) ≠ aeval yc (centered p s) := by
      by_contra! h
      exact hne (centered_separates x p hc hfun yc (fun s => (h s).symm))
    obtain ⟨s, hs⟩ := hd
    have hf (t : ℂ) (ht : centered p s - C t ∈ Q) : False := by
      have hv (y : Params) (hy : y ∈ zeroLocus ℂ Q) : aeval y (centered p s) = t :=
        sub_eq_zero.mp (by simpa only [map_sub, aeval_C, Algebra.algebraMap_self_apply] using hy _ ht)
      exact hs ((hv x hx).trans (hv yc hyc).symm)
    exact gain_on_curve hQ parameter param_inj param_fin U p x hx hmax hpos hfix (centered p s) hf
      (.inr ⟨s, rfl, fun y hy => (hval y hy).trans (hval x hx).symm⟩)
  · exact gain_on_curve hQ parameter param_inj param_fin U p x hx hmax hpos hfix (excess U p)
      (fun t ht => hL ⟨t, ht⟩) (.inl rfl)

/-- Every strict violation yields one with at least seven contacts. -/
theorem reach_seven_contacts (U : unitary Mat) (p : Perm)
    (h : ∃ x : Params, (∀ s, height p s x ≤ 0) ∧ 0 < (aeval x (excess U p)).re) :
    ∃ x : Params, (∀ s, height p s x ≤ 0) ∧ 0 < (aeval x (excess U p)).re ∧
      7 ≤ (contacts p x).card := by
  obtain ⟨x, hx, hcard⟩ := reach_seven (contacts p)
    (fun x => (∀ s, height p s x ≤ 0) ∧ 0 < (aeval x (excess U p)).re)
    (fun x hx hc => by
      obtain ⟨y, hy, hp, hn⟩ := grow_below_seven U p x hx.1 hx.2 hc
      exact ⟨y, ⟨hy, hp⟩, hn⟩) h
  exact ⟨x, hx.1, hx.2, hcard⟩

end OMA.MDO4.CurveContactGrowth
