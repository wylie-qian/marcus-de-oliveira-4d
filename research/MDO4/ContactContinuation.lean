import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! Affine polynomial fibers and their coordinate images. -/

namespace OMA.MDO4.ContactContinuation

open MvPolynomial
open Filter Topology

open scoped BigOperators ContDiff NNReal Topology

variable {K : Type*} [Field K] {m n : ℕ}

private noncomputable def specialize (x : Fin n → K) (r : ℕ) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun i => if i.val < r then C (x i) else X i

private noncomputable def partialIdeal (x : Fin n → K) (r : ℕ) : Ideal (MvPolynomial (Fin n) K) :=
  RingHom.ker (specialize x r).toRingHom

private instance partialIdeal_prime (x : Fin n → K) (r : ℕ) : (partialIdeal x r).IsPrime :=
  RingHom.ker_isPrime _

private theorem partialIdeal_le (x : Fin n → K) {r s : ℕ} (hrs : r ≤ s) :
    partialIdeal x r ≤ partialIdeal x s := by
  have he : (specialize x s).comp (specialize x r) = specialize x s := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i.val < r
    · simp [specialize, hi, hi.trans_le hrs]
    · simp [specialize, hi]
  intro p hp
  change specialize x r p = 0 at hp
  change specialize x s p = 0
  rw [← he]
  simp [hp]

private theorem partialIdeal_lt (x : Fin n → K) {r s : ℕ} (hrs : r < s) (hs : s ≤ n) :
    partialIdeal x r < partialIdeal x s := by
  refine lt_of_le_not_ge (partialIdeal_le x hrs.le) ?_
  intro h
  let i : Fin n := ⟨r, hrs.trans_le hs⟩
  have hp : X i - C (x i) ∈ partialIdeal x s := by
    change specialize x s (X i - C (x i)) = 0
    simp [specialize, i, hrs]
  have hz : specialize x r (X i - C (x i)) = 0 := h hp
  have he := congrArg (MvPolynomial.eval fun _ => x i + 1) hz
  simp [specialize, i] at he

private theorem partialIdeal_last (x : Fin n → K) :
    partialIdeal x n = vanishingIdeal K {x} := by
  let f : MvPolynomial (Fin n) K →ₐ[K] K := aeval x
  have h : specialize x n = (Algebra.ofId K _).comp f := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [specialize, f, Algebra.ofId_apply]
  ext p
  rw [mem_vanishingIdeal_singleton_iff]
  change specialize x n p = 0 ↔ f p = 0
  rw [h]
  change C (f p) = 0 ↔ f p = 0
  simp

/-- The evaluation ideal of a point in `n`-dimensional affine space has height at least `n`. -/
theorem point_height_ge (x : Fin n → K) : (n : ℕ∞) ≤ (vanishingIdeal K {x}).height := by
  have h (r : ℕ) (hr : r ≤ n) : (r : ℕ∞) ≤ (partialIdeal x r).height := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.cast_succ]
      calc
        (r : ℕ∞) + 1 ≤ (partialIdeal x r).height + 1 := by gcongr; exact ih (by omega)
        _ ≤ (partialIdeal x (r + 1)).height :=
          Ideal.height_add_one_le_of_lt_of_isPrime (partialIdeal_lt x (Nat.lt_succ_self r) hr)
  rw [← partialIdeal_last x]
  exact h n le_rfl

/-- Equations fixing each polynomial at its value at the base point. -/
noncomputable def fiberIdeal (f : Fin m → MvPolynomial (Fin n) K) (x : Fin n → K) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span (Set.range fun i => f i - C (aeval x (f i)))

theorem mem_zeroLocus_fiberIdeal (f : Fin m → MvPolynomial (Fin n) K) (x y : Fin n → K) :
    y ∈ zeroLocus K (fiberIdeal f x) ↔ ∀ i, aeval y (f i) = aeval x (f i) := by
  rw [fiberIdeal, zeroLocus_span]
  simp [sub_eq_zero]

/-- Fewer equations than variables leave a positive-dimensional component through the base point. -/
theorem exists_minimal_prime_lt_point (f : Fin m → MvPolynomial (Fin n) K)
    (x : Fin n → K) (hm : m < n) :
    ∃ P ∈ (fiberIdeal f x).minimalPrimes, P < vanishingIdeal K {x} := by
  classical
  let g (i : Fin m) := f i - C (aeval x (f i))
  let s := Finset.univ.image g
  have hs : (s : Set (MvPolynomial (Fin n) K)) = Set.range g := by simp [s]
  have hle : fiberIdeal f x ≤ vanishingIdeal K {x} := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    simp
  obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le hle
  have hP' : P ∈ (Ideal.span (s : Set (MvPolynomial (Fin n) K))).minimalPrimes := by
    rw [hs]
    exact hP
  have hcard : s.card ≤ m := by simpa [s] using Finset.card_image_le (s := Finset.univ) (f := g)
  have hPm : P.height ≤ (m : ℕ∞) := (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP').trans
    (by exact_mod_cast hcard)
  refine ⟨P, hP, lt_of_le_of_ne hPx (fun he => ?_)⟩
  rw [he] at hPm
  exact (not_le_of_gt (by exact_mod_cast hm : (m : ℕ∞) < n)) ((point_height_ge x).trans hPm)

/-- A prime component strictly below the evaluation ideal has a distinct rational point. -/
theorem exists_distinct_point_of_prime_lt [IsAlgClosed K] (P : Ideal (MvPolynomial (Fin n) K))
    [P.IsPrime] (x : Fin n → K) (hPx : P < vanishingIdeal K {x}) :
    ∃ y ∈ zeroLocus K P, y ≠ x := by
  obtain ⟨p, hpx, hpP⟩ := SetLike.exists_of_lt hPx
  have hp : p ∉ vanishingIdeal K (zeroLocus K P) := by simpa using hpP
  rw [mem_vanishingIdeal_iff] at hp
  push Not at hp
  obtain ⟨y, hy, hpy⟩ := hp
  refine ⟨y, hy, fun he => ?_⟩
  subst y
  exact hpy ((mem_vanishingIdeal_singleton_iff x p).mp hpx)

/-- A fiber with fewer equations than variables has another rational point. -/
theorem exists_distinct_point_on_fiber [IsAlgClosed K] (f : Fin m → MvPolynomial (Fin n) K)
    (x : Fin n → K) (hm : m < n) :
    ∃ y, y ≠ x ∧ ∀ i, aeval y (f i) = aeval x (f i) := by
  obtain ⟨P, hP, hPx⟩ := exists_minimal_prime_lt_point f x hm
  have := hP.isPrime
  obtain ⟨y, hy, hyx⟩ := exists_distinct_point_of_prime_lt P x hPx
  exact ⟨y, hyx, (mem_zeroLocus_fiberIdeal f x y).mp (zeroLocus_anti_mono hP.le hy)⟩

private theorem exists_basicOpen_of_generic {R : Type*} [CommRing R] [IsDomain R]
    (S : Set (PrimeSpectrum R)) (hS : Topology.IsConstructible S)
    (h0 : (⟨⊥, inferInstance⟩ : PrimeSpectrum R) ∈ S) :
    ∃ g : R, g ≠ 0 ∧ (↑(PrimeSpectrum.basicOpen g) : Set (PrimeSpectrum R)) ⊆ S := by
  obtain ⟨T, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hS
  change (⟨⊥, inferInstance⟩ : PrimeSpectrum R) ∈ ⋃ C ∈ T, C.toSet at h0
  obtain ⟨C, hC, h0C⟩ := Set.mem_iUnion₂.mp h0
  have hg (i : Fin C.n) : C.g i = 0 := Ideal.mem_bot.mp
    ((PrimeSpectrum.mem_zeroLocus _ _).mp h0C.1 (Set.mem_range_self i))
  have hf : C.f ≠ 0 := by
    intro h
    apply h0C.2
    apply (PrimeSpectrum.mem_zeroLocus _ _).mpr
    rintro _ rfl
    exact h.symm ▸ zero_mem _
  refine ⟨C.f, hf, fun q hq => Set.mem_iUnion₂.mpr ⟨C, hC, ?_⟩⟩
  refine ⟨(PrimeSpectrum.mem_zeroLocus _ _).mpr ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    simp [hg i]
  · intro h
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hq
      ((PrimeSpectrum.mem_zeroLocus _ _).mp h (Set.mem_singleton _))

private theorem contraction_eq_bot [IsAlgClosed K] (P : Ideal (MvPolynomial (Fin n) K))
    [P.IsPrime] (f : MvPolynomial (Fin n) K) (hf : ∀ t : K, f - C t ∉ P) :
    P.comap (Polynomial.aeval f : Polynomial K →ₐ[K] MvPolynomial (Fin n) K).toRingHom = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro q hq
  rw [Ideal.mem_bot]
  by_contra hn
  let a := Ideal.Quotient.mk P f
  have he : Polynomial.aeval a = (Ideal.Quotient.mkₐ K P).comp (Polynomial.aeval f) := by
    apply Polynomial.algHom_ext
    simp [a]
  have ha : IsIntegral K a := IsAlgebraic.isIntegral ⟨q, hn, by
    rw [he]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hq⟩
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible ha)
  have hmon := (minpoly.monic ha).leadingCoeff
  have h := minpoly.aeval K a
  rw [Polynomial.eq_X_add_C_of_degree_eq_one hdeg, hmon, Polynomial.C_1, one_mul,
    map_add, Polynomial.aeval_X, Polynomial.aeval_C] at h
  apply hf (-(minpoly K a).coeff 0)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub]
  change a - algebraMap K (MvPolynomial (Fin n) K ⧸ P) (-(minpoly K a).coeff 0) = 0
  simpa [map_neg, sub_neg_eq_add] using h

/-- A nonconstant coordinate on a prime affine component contains a principal open
subset of the affine line in its image on rational points. -/
theorem exists_polynomial_image_compl_of_nonconstant [IsAlgClosed K]
    (P : Ideal (MvPolynomial (Fin n) K)) [P.IsPrime] (f : MvPolynomial (Fin n) K)
    (hf : ∀ t : K, f - C t ∉ P) :
    ∃ g : Polynomial K, g ≠ 0 ∧ ∀ t : K, g.eval t ≠ 0 →
      ∃ x ∈ zeroLocus K P, aeval x f = t := by
  let φ : Polynomial K →ₐ[K] MvPolynomial (Fin n) K := Polynomial.aeval f
  have hC : φ.toRingHom.comp Polynomial.C = algebraMap K (MvPolynomial (Fin n) K) := by
    ext t
    simp [φ]
  have hft : (φ.toRingHom.comp Polynomial.C).FiniteType := by
    rw [hC]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hφ : φ.toRingHom.FinitePresentation := RingHom.FinitePresentation.of_finiteType.mp
    (RingHom.FiniteType.of_comp_finiteType hft)
  let V := PrimeSpectrum.zeroLocus (P : Set (MvPolynomial (Fin n) K))
  have hV : Topology.IsConstructible V := by
    rw [← Topology.isConstructible_compl]
    exact (PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg (IsNoetherian.noetherian P)).isConstructible
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
  let qP : PrimeSpectrum (MvPolynomial (Fin n) K) := ⟨P, inferInstance⟩
  have hqP : qP ∈ V := (PrimeSpectrum.mem_zeroLocus _ _).mpr subset_rfl
  have hbot : PrimeSpectrum.comap φ.toRingHom qP = (⟨⊥, inferInstance⟩ : PrimeSpectrum (Polynomial K)) :=
    PrimeSpectrum.ext (contraction_eq_bot P f hf)
  obtain ⟨g, hg, hsub⟩ := exists_basicOpen_of_generic (PrimeSpectrum.comap φ.toRingHom '' V)
    (PrimeSpectrum.isConstructible_comap_image hφ hV) ⟨qP, hqP, hbot⟩
  refine ⟨g, hg, fun t ht => ?_⟩
  let p : PrimeSpectrum (Polynomial K) :=
    ⟨RingHom.ker (Polynomial.evalRingHom t), RingHom.ker_isPrime _⟩
  have hpOpen : p ∈ PrimeSpectrum.basicOpen g := (PrimeSpectrum.mem_basicOpen _ _).mpr ht
  obtain ⟨q, hq, hqp⟩ := hsub hpOpen
  have hp : Polynomial.X - Polynomial.C t ∈ p.asIdeal := by
    change Polynomial.eval t (Polynomial.X - Polynomial.C t) = 0
    simp
  have hqf : f - C t ∈ q.asIdeal := by
    rw [← hqp] at hp
    change φ (Polynomial.X - Polynomial.C t) ∈ q.asIdeal at hp
    simpa [φ] using hp
  obtain ⟨M, hM, hqM⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
  obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hM
  have hxP : P ≤ vanishingIdeal K {x} := hx ▸ ((PrimeSpectrum.mem_zeroLocus _ _).mp hq).trans hqM
  have hxF : f - C t ∈ vanishingIdeal K {x} := hx ▸ hqM hqf
  refine ⟨x, fun p hp => (mem_vanishingIdeal_singleton_iff x p).mp (hxP hp), ?_⟩
  rw [mem_vanishingIdeal_singleton_iff] at hxF
  simpa [sub_eq_zero] using hxF

/-- A polynomial coordinate with two distinct values on a prime component has cofinite image. -/
theorem cofinite_image_of_two_values [IsAlgClosed K]
    (P : Ideal (MvPolynomial (Fin n) K)) [P.IsPrime] (f : MvPolynomial (Fin n) K)
    {x y : Fin n → K} (hx : x ∈ zeroLocus K P) (hy : y ∈ zeroLocus K P)
    (hne : aeval x f ≠ aeval y f) :
    ((fun p : Fin n → K => aeval p f) '' zeroLocus K P)ᶜ.Finite := by
  have hf (t : K) : f - C t ∉ P := by
    intro ht
    have hxt : aeval x f = t := by simpa [sub_eq_zero] using hx _ ht
    have hyt : aeval y f = t := by simpa [sub_eq_zero] using hy _ ht
    exact hne (hxt.trans hyt.symm)
  obtain ⟨g, hg, hs⟩ := exists_polynomial_image_compl_of_nonconstant P f hf
  apply (Polynomial.finite_setOfPred_isRoot hg).subset
  intro t ht
  change g.eval t = 0
  by_contra h
  exact ht (hs t h)

/-- A complete coordinate list separating the base point has a cofinite coordinate
image on a prime component of any fiber cut out by fewer equations than variables. -/
theorem exists_cofinite_coordinate_on_fiber [IsAlgClosed K] {ι : Type*}
    (f : Fin m → MvPolynomial (Fin n) K) (d : ι → MvPolynomial (Fin n) K)
    (x : Fin n → K) (hm : m < n)
    (hsep : ∀ y, (∀ i, aeval y (d i) = aeval x (d i)) → y = x) :
    ∃ P ∈ (fiberIdeal f x).minimalPrimes, P < vanishingIdeal K {x} ∧
      ∃ i, ((fun p : Fin n → K => aeval p (d i)) '' zeroLocus K P)ᶜ.Finite := by
  obtain ⟨P, hP, hPx⟩ := exists_minimal_prime_lt_point f x hm
  have := hP.isPrime
  have hx : x ∈ zeroLocus K P := fun z hz =>
    (mem_vanishingIdeal_singleton_iff x z).mp (hPx.le hz)
  obtain ⟨y, hy, hyx⟩ := exists_distinct_point_of_prime_lt P x hPx
  have hd : ∃ i, aeval x (d i) ≠ aeval y (d i) := by
    by_contra! h
    exact hyx (hsep y (fun i => (h i).symm))
  obtain ⟨i, hi⟩ := hd
  exact ⟨P, hP, hPx, i, cofinite_image_of_two_values P (d i) hx hy hi⟩

/-- Specialization of the coefficients in a polynomial over the complex affine line. -/
noncomputable def specializePolynomial (P : Polynomial (Polynomial ℂ)) (t : ℂ) : Polynomial ℂ :=
  P.map (Polynomial.evalRingHom t)

/-- The pairs of a parameter and a root of its specialized polynomial. -/
noncomputable def rootLocus (P : Polynomial (Polynomial ℂ)) : Set (ℂ × ℂ) :=
  {p | (specializePolynomial P p.1).eval p.2 = 0}

private theorem contDiff_eval_pair (P : Polynomial (Polynomial ℂ)) :
    ContDiff ℂ ⊤ (fun p : ℂ × ℂ => (specializePolynomial P p.1).eval p.2) := by
  simp_rw [specializePolynomial, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
    Polynomial.coe_evalRingHom]
  have hcoeff (i : ℕ) : ContDiff ℂ ⊤ (fun p : ℂ × ℂ => (P.coeff i).eval p.1) := by
    simp_rw [Polynomial.eval_eq_sum_range]
    fun_prop
  fun_prop (disch := exact hcoeff _)

/-- Around a simple specialized root the root locus is the graph of a complex-smooth function. -/
theorem exists_local_root_graph (P : Polynomial (Polynomial ℂ)) (p : ℂ × ℂ)
    (hp : p ∈ rootLocus P) (hsimple : (specializePolynomial P p.1).derivative.eval p.2 ≠ 0) :
    ∃ ψ : ℂ → ℂ, ContDiffAt ℂ ⊤ ψ p.1 ∧ ψ p.1 = p.2 ∧
      (∀ᶠ t in 𝓝 p.1, (t, ψ t) ∈ rootLocus P) ∧
      (∀ᶠ q in 𝓝 p, q ∈ rootLocus P ↔ ψ q.1 = q.2) := by
  let F (q : ℂ × ℂ) := (specializePolynomial P q.1).eval q.2
  have hF : ContDiffAt ℂ ⊤ F p := (contDiff_eval_pair P).contDiffAt
  let d := (specializePolynomial P p.1).derivative.eval p.2
  have hline : HasFDerivAt (fun z : ℂ => (p.1, z)) (ContinuousLinearMap.inr ℂ ℂ ℂ) p.2 := by
    simpa using ((ContinuousLinearMap.inr ℂ ℂ ℂ).hasFDerivAt (x := p.2)).const_add (p.1, 0)
  have hpartial : HasFDerivAt (fun z : ℂ => (specializePolynomial P p.1).eval z)
      ((1 : ℂ →L[ℂ] ℂ).smulRight d) p.2 := ((specializePolynomial P p.1).hasDerivAt p.2).hasFDerivAt
  have hD : fderiv ℂ F p ∘L ContinuousLinearMap.inr ℂ ℂ ℂ =
      (1 : ℂ →L[ℂ] ℂ).smulRight d := by
    have he := ((hF.differentiableAt (by simp)).hasFDerivAt).comp p.2 hline
    exact he.unique hpartial
  have hinv : (fderiv ℂ F p ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [hD]
    have hd : d ≠ 0 := hsimple
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := d⁻¹ • (1 : ℂ →L[ℂ] ℂ)) ?_ ?_
    · ext
      simp [smul_eq_mul, hd]
    · ext
      simp [smul_eq_mul, hd]
  have hn : (⊤ : ℕ∞ω) ≠ 0 := by simp
  let ψ := hF.implicitFunction hn hinv
  have h0 : F p = 0 := hp
  refine ⟨ψ, hF.contDiffAt_implicitFunction hn hinv, hF.implicitFunction_apply_self hn hinv, ?_, ?_⟩
  · simpa [rootLocus, ψ, F, h0] using hF.eventually_apply_implicitFunction hn hinv
  · simpa [rootLocus, ψ, F, h0] using hF.eventually_apply_eq_iff_implicitFunction hn hinv

/-- Projection of the root locus to its parameter. -/
def rootProjection (P : Polynomial (Polynomial ℂ)) : rootLocus P → ℂ :=
  fun p => p.val.1

private theorem continuous_rootProjection (P : Polynomial (Polynomial ℂ)) :
    Continuous (rootProjection P) := continuous_fst.comp continuous_subtype_val

private theorem isClosed_rootLocus (P : Polynomial (Polynomial ℂ)) : IsClosed (rootLocus P) :=
  isClosed_eq (contDiff_eval_pair P).continuous continuous_const

private theorem specialize_monic (P : Polynomial (Polynomial ℂ)) (hP : P.Monic) (a : ℂ) :
    (specializePolynomial P a).Monic := hP.map _

/-- The projection of a monic root locus is proper, by a uniform root bound on
each compact set of parameters. -/
theorem isProperMap_rootProjection (P : Polynomial (Polynomial ℂ)) (hP : P.Monic) :
    IsProperMap (rootProjection P) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_rootProjection P, fun {T} hT => ?_⟩
  let g (a : ℂ) : ℝ≥0 := (∑ j ∈ Finset.range P.natDegree, ‖(P.coeff j).eval a‖₊) + 1
  have hcoeff (j : ℕ) : Continuous (fun a : ℂ => (P.coeff j).eval a) := by
    simp_rw [Polynomial.eval_eq_sum_range]
    fun_prop
  have hg : Continuous g := continuous_finsetSum _ (fun j _ => (hcoeff j).nnnorm) |>.add continuous_const
  obtain ⟨R, hR⟩ := (hT.image hg).bddAbove
  have himage : Subtype.val '' ((rootProjection P) ⁻¹' T) = rootLocus P ∩ Prod.fst ⁻¹' T := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.property, hq⟩
    · rintro ⟨hp, hpt⟩
      exact ⟨⟨p, hp⟩, hpt, rfl⟩
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [himage]
  refine (hT.prod (isCompact_closedBall (0 : ℂ) (R : ℝ))).of_isClosed_subset
    ((isClosed_rootLocus P).inter (hT.isClosed.preimage continuous_fst)) ?_
  rintro ⟨a, b⟩ ⟨hb, ha⟩
  refine ⟨ha, ?_⟩
  let p := specializePolynomial P a
  have hm : p.Monic := specialize_monic P hP a
  have hd : p.natDegree = P.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Polynomial.evalRingHom a) (by simp [hP])
  have hB : p.cauchyBound ≤ g a := by
    rw [Polynomial.cauchyBound, hm.leadingCoeff, nnnorm_one, div_one]
    change (Finset.range p.natDegree).sup (fun j => ‖p.coeff j‖₊) + 1 ≤
      (∑ j ∈ Finset.range P.natDegree, ‖(P.coeff j).eval a‖₊) + 1
    apply add_le_add_left
    rw [hd]
    apply Finset.sup_le
    intro j hj
    have he : p.coeff j = (P.coeff j).eval a := by
      simp [p, specializePolynomial, Polynomial.coe_evalRingHom]
    rw [he]
    exact Finset.single_le_sum (f := fun i => ‖(P.coeff i).eval a‖₊) (fun _ _ => zero_le) hj
  have hn : ‖b‖₊ ≤ R := ((Polynomial.IsRoot.norm_lt_cauchyBound hm.ne_zero hb).le.trans hB).trans
    (hR (Set.mem_image_of_mem g ha))
  rw [Metric.mem_closedBall, dist_zero_right]
  exact_mod_cast hn

private theorem finite_rootProjection_fiber (P : Polynomial (Polynomial ℂ)) (hP : P.Monic) (a : ℂ) :
    ((rootProjection P) ⁻¹' {a}).Finite := by
  let g (p : rootLocus P) := p.val.2
  have hs : g '' ((rootProjection P) ⁻¹' {a}) ⊆ {b | (specializePolynomial P a).IsRoot b} := by
    rintro _ ⟨p, hp, rfl⟩
    have h : p.val.1 = a := hp
    have he : (specializePolynomial P p.val.1).IsRoot (g p) := p.property
    change (specializePolynomial P a).IsRoot (g p)
    simpa only [h] using he
  apply ((Polynomial.finite_setOfPred_isRoot (specialize_monic P hP a).ne_zero).subset hs).of_finite_image
  intro u hu v hv h
  apply Subtype.ext
  exact Prod.ext ((show u.val.1 = a from hu).trans (show v.val.1 = a from hv).symm) h

private theorem isLocalHomeomorphOn_rootProjection (P : Polynomial (Polynomial ℂ))
    (V : Set ℂ) (hV : ∀ a ∈ V, ∀ b : ℂ, (specializePolynomial P a).eval b = 0 →
      (specializePolynomial P a).derivative.eval b ≠ 0) :
    IsLocalHomeomorphOn (rootProjection P) ((rootProjection P) ⁻¹' V) := by
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro p hp
  obtain ⟨ψ, hψ, hψp, _, hgraph⟩ := exists_local_root_graph P p.val p.property
    (hV p.val.1 hp p.val.2 p.property)
  obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.mp hψ.analyticAt.eventually_analyticAt
  obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.mp hgraph
  let G (a : ℂ) := (a, ψ a)
  have hG : ContinuousOn G O := continuousOn_id.prodMk
    (fun a ha => (hO a ha).continuousAt.continuousWithinAt)
  let B := O ∩ G ⁻¹' W
  have hBo : IsOpen B := hG.isOpen_inter_preimage hOo hWo
  have hpB : p.val.1 ∈ B := ⟨hpO, by simpa [G, hψp] using hpW⟩
  let S := (Subtype.val : rootLocus P → ℂ × ℂ) ⁻¹' W ∩ rootProjection P ⁻¹' B
  have hSo : IsOpen S := (hWo.preimage continuous_subtype_val).inter
    (hBo.preimage (continuous_rootProjection P))
  let forward (q : S) : B := ⟨q.val.val.1, q.property.2⟩
  let inv (a : B) : S :=
    ⟨⟨G a.val, (hW (G a.val) a.property.2).mpr rfl⟩, a.property.2, a.property⟩
  have hGc : Continuous (fun a : B => G a.val) :=
    continuousOn_iff_continuous_domRestrict.mp (hG.mono Set.inter_subset_left)
  let e : S ≃ₜ B :=
    { toFun := forward
      invFun := inv
      left_inv q := by
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext rfl ((hW q.val.val q.property.1).mp q.val.property)
      right_inv a := Subtype.ext rfl
      continuous_toFun := ((continuous_rootProjection P).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hGc.subtype_mk _).subtype_mk _ }
  refine ⟨S, hSo.mem_nhds ⟨hpW, hpB⟩, ?_⟩
  exact hBo.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- On any subset of parameters with only simple roots, a monic polynomial
family gives a finite covering in the Euclidean topology. -/
theorem isCoveringMapOn_rootProjection (P : Polynomial (Polynomial ℂ)) (hP : P.Monic)
    (V : Set ℂ) (hV : ∀ a ∈ V, ∀ b : ℂ, (specializePolynomial P a).eval b = 0 →
      (specializePolynomial P a).derivative.eval b ≠ 0) : IsCoveringMapOn (rootProjection P) V :=
  (isProperMap_rootProjection P hP).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun a _ => finite_rootProjection_fiber P hP a) (isLocalHomeomorphOn_rootProjection P V hV)

private theorem exists_polynomial_multiple_in_base {R F : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] (p : Polynomial F) :
    ∃ a : R, a ≠ 0 ∧ ∃ q : Polynomial R,
      q.map (algebraMap R F) = Polynomial.C (algebraMap R F a) * p := by
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) p.support p.coeff
  have h := (Polynomial.lifts_iff_coeff_lifts (f := algebraMap R F)
      (Polynomial.C (algebraMap R F (s : R)) * p)).mpr (fun i => by
    rw [Polynomial.coeff_C_mul]
    by_cases hi : i ∈ p.support
    · obtain ⟨r, hr⟩ := hs i hi
      exact ⟨r, by simpa only [Algebra.smul_def] using hr⟩
    · rw [Polynomial.notMem_support_iff.mp hi, mul_zero]
      exact ⟨0, map_zero _⟩)
  obtain ⟨q, hq⟩ := (Polynomial.lifts_iff_set_range _).mp h
  exact ⟨s, nonZeroDivisors.coe_ne_zero s, q, hq⟩

private theorem exists_bezout_multiple_of_separable {R F : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] (P : Polynomial R)
    (hsep : (P.map (algebraMap R F)).Separable) :
    ∃ A B : Polynomial R, ∃ g : R, g ≠ 0 ∧ A * P + B * P.derivative = Polynomial.C g := by
  obtain ⟨A, B, h⟩ := (Polynomial.separable_def' _).mp hsep
  obtain ⟨a, ha, A', hA⟩ := exists_polynomial_multiple_in_base (R := R) A
  obtain ⟨b, hb, B', hB⟩ := exists_polynomial_multiple_in_base (R := R) B
  refine ⟨Polynomial.C b * A', Polynomial.C a * B', a * b, mul_ne_zero ha hb, ?_⟩
  apply Polynomial.map_injective _ (IsFractionRing.injective R F)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA, hB,
    ← Polynomial.derivative_map, map_mul]
  linear_combination (Polynomial.C (algebraMap R F a) * Polynomial.C (algebraMap R F b)) * h

/-- A monic polynomial separable over the rational function field gives a finite
covering on the complement of a finite set of parameters. -/
theorem exists_cover_of_separable (P : Polynomial (Polynomial ℂ)) (hP : P.Monic)
    (hsep : (P.map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))).Separable) :
    ∃ g : Polynomial ℂ, g ≠ 0 ∧ IsCoveringMapOn (rootProjection P) {a | g.eval a ≠ 0} := by
  obtain ⟨A, B, g, hg, h⟩ := exists_bezout_multiple_of_separable P hsep
  refine ⟨g, hg, isCoveringMapOn_rootProjection P hP _ ?_⟩
  intro a ha b h0 h1
  have he := congrArg (fun Q : Polynomial (Polynomial ℂ) => (specializePolynomial Q a).eval b) h
  simp only [specializePolynomial, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C, ← Polynomial.derivative_map,
    Polynomial.coe_evalRingHom] at he
  change (specializePolynomial A a).eval b * (specializePolynomial P a).eval b +
    (specializePolynomial B a).eval b * (specializePolynomial P a).derivative.eval b = g.eval a at he
  rw [h0, h1, mul_zero, mul_zero, add_zero] at he
  exact ha he.symm

private noncomputable def rightHalfPlaneHomeomorph : ℂ ≃ₜ {z : ℂ // 0 < z.re} where
  toFun z := ⟨⟨Real.exp z.re, z.im⟩, Real.exp_pos _⟩
  invFun z := ⟨Real.log z.val.re, z.val.im⟩
  left_inv z := Complex.ext (Real.log_exp z.re) rfl
  right_inv z := Subtype.ext (Complex.ext (Real.exp_log z.property) rfl)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((Real.continuous_exp.comp Complex.continuous_re).prodMk Complex.continuous_im)
  continuous_invFun := by
    have hlog : Continuous (fun z : {z : ℂ // 0 < z.re} => Real.log z.val.re) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      have hz : ContinuousAt (fun z : {z : ℂ // 0 < z.re} => z.val.re) z :=
        (Complex.continuous_re.comp continuous_subtype_val).continuousAt
      exact ContinuousAt.comp (f := fun z : {z : ℂ // 0 < z.re} => z.val.re) (x := z)
        (Real.continuousAt_log z.property.ne') hz
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (hlog.prodMk (Complex.continuous_im.comp continuous_subtype_val))

/-- Deleting a finite set from the open right half-plane leaves a path-connected set. -/
theorem isPathConnected_rightHalfPlane_sdiff {s : Set ℂ} (hs : s.Finite) :
    IsPathConnected ({z : ℂ | 0 < z.re} \ s) := by
  let H := rightHalfPlaneHomeomorph
  let f : ℂ → ℂ := fun z => (H z).val
  have hf : Function.Injective f := Subtype.val_injective.comp H.injective
  have hs' : (f ⁻¹' s).Finite := hs.preimage hf.injOn
  have hrank : 1 < Module.rank ℝ ℂ := by simp
  have hpath := Set.Countable.isPathConnected_compl_of_one_lt_rank hrank hs'.countable
  have he : f '' (f ⁻¹' s)ᶜ = {z : ℂ | 0 < z.re} \ s := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(H a).property, ha⟩
    · intro hz
      obtain ⟨a, ha⟩ := H.surjective ⟨z, hz.1⟩
      have heq : f a = z := congrArg Subtype.val ha
      refine ⟨a, fun hx => hz.2 ?_, heq⟩
      change f a ∈ s at hx
      exact heq ▸ hx
  rw [← he]
  exact hpath.image (continuous_subtype_val.comp H.continuous)

/-- A sheet reached from the initial point over the punctured half-plane reaches
every parameter in that half-plane by a lifted path. -/
theorem exists_joined_over_rightHalfPlane_sdiff {E : Type*} [TopologicalSpace E]
    (p : E → ℂ) {s : Set ℂ} (hs : s.Finite)
    (hcover : IsCoveringMapOn p ({z : ℂ | 0 < z.re} \ s)) {x : E} {a : ℂ}
    (hx : p x ∈ {z : ℂ | 0 < z.re} \ s) (ha : a ∈ {z : ℂ | 0 < z.re} \ s) :
    ∃ y, p y = a ∧ JoinedIn (p ⁻¹' ({z : ℂ | 0 < z.re} \ s)) x y := by
  let V := {z : ℂ | 0 < z.re} \ s
  have := isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_rightHalfPlane_sdiff hs)
  let x' : p ⁻¹' V := ⟨x, hx⟩
  let a' : V := ⟨a, ha⟩
  let γ := PathConnectedSpace.somePath (V.restrictPreimage p x') a'
  obtain ⟨Γ, hΓ, hΓ0⟩ := hcover.isCoveringMap_restrictPreimage.exists_path_lifts γ.toContinuousMap x' γ.source
  refine ⟨(Γ 1).val, ?_, ?_⟩
  · have he := congrArg Subtype.val (congrFun hΓ 1)
    change p (Γ 1).val = (γ 1).val at he
    exact he.trans (congrArg Subtype.val γ.target)
  · refine ⟨⟨⟨fun t => (Γ t).val, continuous_subtype_val.comp Γ.continuous⟩,
      congrArg Subtype.val hΓ0, rfl⟩, fun t => (Γ t).property⟩

/-- Above an open convex set of simple parameters, each chosen root extends to
a single-valued holomorphic branch on that set. -/
theorem exists_analytic_branch_of_convex (P : Polynomial (Polynomial ℂ)) (hP : P.Monic)
    (V : Set ℂ) (hVo : IsOpen V) (hVc : Convex ℝ V)
    (hV : ∀ a ∈ V, ∀ b : ℂ, (specializePolynomial P a).eval b = 0 →
      (specializePolynomial P a).derivative.eval b ≠ 0)
    (p : ℂ × ℂ) (hp : p ∈ rootLocus P) (hpV : p.1 ∈ V) :
    ∃ ψ : ℂ → ℂ, AnalyticOnNhd ℂ ψ V ∧ ψ p.1 = p.2 ∧ ∀ t ∈ V, (t, ψ t) ∈ rootLocus P := by
  classical
  have := hVc.contractibleSpace ⟨p.1, hpV⟩
  have : SimplyConnectedSpace V := SimplyConnectedSpace.ofContractible V
  have := hVo.locallyPathConnectedSpace
  let a₀ : V := ⟨p.1, hpV⟩
  let e₀ : rootLocus P := ⟨p, hp⟩
  let f : C(V, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨G, hG, _⟩ := (isCoveringMapOn_rootProjection P hP V hV).existsUnique_continuousMap_lifts
    f (a₀ := a₀) (e₀ := e₀) rfl (fun a => a.property)
  let ψ (t : ℂ) := if ht : t ∈ V then (G ⟨t, ht⟩).val.2 else 0
  have hroot (t : ℂ) (ht : t ∈ V) : (t, ψ t) ∈ rootLocus P := by
    have he : (G ⟨t, ht⟩).val.1 = t := congrFun hG.2 ⟨t, ht⟩
    have hf : (t, ψ t) = (G ⟨t, ht⟩).val := Prod.ext he.symm (by simp [ψ, ht])
    exact hf ▸ (G ⟨t, ht⟩).property
  have hψ : ContinuousOn ψ V := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : V.domRestrict ψ = fun a : V => (G a).val.2 := by
      funext a
      simp [Set.domRestrict, ψ, a.property]
    rw [he]
    exact (continuous_snd.comp continuous_subtype_val).comp G.continuous
  refine ⟨ψ, ?_, ?_, hroot⟩
  · intro t ht
    obtain ⟨χ, hχ, _, _, hgraph⟩ := exists_local_root_graph P (t, ψ t) (hroot t ht)
      (hV t ht (ψ t) (hroot t ht))
    apply hχ.analyticAt.congr
    have hc : ContinuousAt (fun u : ℂ => (u, ψ u)) t := continuousAt_id.prodMk
      ((hψ t ht).continuousAt (hVo.mem_nhds ht))
    filter_upwards [hc.tendsto.eventually hgraph, hVo.mem_nhds ht] with u hg hu
    exact hg.mp (hroot u hu)
  · simpa only [ψ, dif_pos hpV] using congrArg (fun e : rootLocus P => e.val.2) hG.1

end OMA.MDO4.ContactContinuation
