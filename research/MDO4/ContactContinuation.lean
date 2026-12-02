import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RingHom.FiniteType
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! Affine polynomial fibers and their coordinate images. -/

namespace OMA.MDO4.ContactContinuation

open MvPolynomial
open Filter Topology

open scoped BigOperators ContDiff IntermediateField NNReal Topology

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

/-- Through any rational point on a positive-dimensional prime component there is
an affine curve, whose coordinate ring is finite over a polynomial ring in one variable. -/
theorem exists_curve_prime_lt_point [IsAlgClosed K] (P : Ideal (MvPolynomial (Fin n) K))
    [P.IsPrime] (x : Fin n → K) (hP : P < vanishingIdeal K {x}) :
    ∃ Q : Ideal (MvPolynomial (Fin n) K), Q.IsPrime ∧ P ≤ Q ∧ Q < vanishingIdeal K {x} ∧
      ringKrullDim (MvPolynomial (Fin n) K ⧸ Q) = 1 ∧
      ∃ g : Polynomial K →ₐ[K] (MvPolynomial (Fin n) K ⧸ Q), Function.Injective g ∧ g.Finite := by
  let M := vanishingIdeal K {x}
  obtain ⟨⟨Q, hQ⟩, hPQ, hcov⟩ := @exists_le_covBy_of_lt {I : Ideal (MvPolynomial (Fin n) K) // I.IsPrime}
    ⟨P, inferInstance⟩ ⟨M, inferInstance⟩ _ _ hP
  have hQM : Q < M := hcov.lt
  let S := MvPolynomial (Fin n) K ⧸ Q
  let f : MvPolynomial (Fin n) K →+* S := Ideal.Quotient.mk Q
  let N : Ideal S := M.map f
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker f = Q := Ideal.mk_ker
  have hMker : RingHom.ker f ≤ M := by rw [hker]; exact hQM.le
  have hN : N.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le hf hMker
  have hNM : N.comap f = M := by
    change (M.map f).comap f = M
    rw [Ideal.comap_map_of_surjective _ hf, ← RingHom.ker_eq_comap_bot, hker, sup_eq_left.mpr hQM.le]
  have hN0 : N ≠ ⊥ := by
    intro hz
    apply hQM.ne
    rw [← hker, RingHom.ker_eq_comap_bot, ← hz, hNM]
  have hNhi : N.height ≤ 1 := by
    apply Ideal.height_le_iff.mpr
    intro I hI hIN
    let J := I.comap f
    have hJQ : Q ≤ J := by rw [← hker]; exact Ideal.ker_le_comap f
    have hmono : StrictMono (Ideal.comap f) :=
      (show Monotone (Ideal.comap f) from fun _ _ h => Ideal.comap_mono h).strictMono_of_injective
        (Ideal.comap_injective_of_surjective f hf)
    have hJM : J < M := hNM ▸ hmono hIN
    have hJ : J = Q := by
      apply le_antisymm _ hJQ
      by_contra h
      exact hcov.2 (show (⟨Q, hQ⟩ : {p : Ideal (MvPolynomial (Fin n) K) // p.IsPrime}) <
        ⟨J, inferInstance⟩ from lt_of_le_not_ge hJQ h) hJM
    have hI₀ : I = ⊥ := Ideal.comap_injective_of_surjective f hf
      (hJ.trans (hker.symm.trans (RingHom.ker_eq_comap_bot f)))
    rw [hI₀, Ideal.height_bot]
    exact zero_lt_one
  obtain ⟨d, g, hginj, hgfin⟩ := exists_finite_inj_algHom_of_fg K S
  let R := MvPolynomial (Fin d) K
  let _ : Algebra R S := g.toRingHom.toAlgebra
  have : Module.Finite R S := RingHom.finite_algebraMap.mpr hgfin
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hginj
  let J := N.comap (algebraMap R S)
  have hJmax : J.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal N
  have : N.LiesOver J := ⟨rfl⟩
  obtain ⟨y, hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hJmax
  have hdy : (d : ℕ∞) ≤ J.height := hy ▸ point_height_ge y
  have hJle : J.height ≤ N.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown J N]
    exact le_self_add
  have hdle : d ≤ 1 := by exact_mod_cast (hdy.trans (hJle.trans hNhi))
  have hlow : (1 : WithBot ℕ∞) ≤ ringKrullDim S := by
    have h := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hN0)
    rw [Ideal.height_bot, zero_add] at h
    exact (WithBot.coe_le_coe.mpr h).trans (Ideal.height_le_ringKrullDim_of_isPrime (I := N))
  have hupper : ringKrullDim S ≤ ringKrullDim R := by
    apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    intro I J h
    exact Ideal.IsIntegral.comap_lt_comap (R := R) (show I.asIdeal < J.asIdeal from h)
  have hdimR : ringKrullDim R = d := by simp [R]
  have hd0 : d ≠ 0 := by
    intro h
    have hdim := hlow.trans hupper
    rw [hdimR, h, Nat.cast_zero] at hdim
    exact (not_le_of_gt zero_lt_one) hdim
  have hdone : d = 1 := by omega
  have hdimS : ringKrullDim S = 1 := le_antisymm (hupper.trans_eq (by simp [hdimR, hdone])) hlow
  subst d
  let e := (MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm
  exact ⟨Q, hQ, hPQ, hQM, hdimS, g.comp e.toAlgHom, hginj.comp e.injective,
    hgfin.comp (RingHom.Finite.of_surjective e.toRingHom e.surjective)⟩

private theorem isMaximal_of_prime_ne_bot_of_dim_le_one {A : Type*} [CommRing A] [IsDomain A]
    (hA : ringKrullDim A ≤ 1) (I : Ideal A) [I.IsPrime] (hI : I ≠ ⊥) : I.IsMaximal := by
  obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I Ideal.IsPrime.ne_top'
  suffices h : I = J by exact h ▸ hJ
  by_contra h
  have hlo : (1 : ℕ∞) ≤ I.height := by
    simpa [Ideal.height_bot] using Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hI)
  have hhi : (2 : ℕ∞) ≤ J.height := by
    calc
      2 = 1 + 1 := by norm_num
      _ ≤ I.height + 1 := by gcongr
      _ ≤ J.height := Ideal.height_add_one_le_of_lt_of_isPrime (hIJ.lt_of_ne h)
  have h₂ : ((2 : ℕ∞) : WithBot ℕ∞) ≤ 1 :=
    (WithBot.coe_le_coe.mpr hhi).trans ((Ideal.height_le_ringKrullDim_of_isPrime (I := J)).trans hA)
  exact (by norm_num : ¬ ((2 : ℕ∞) : WithBot ℕ∞) ≤ 1) h₂

/-- On an affine curve, every nonzero coordinate-ring element divides a
nonzero polynomial in any transcendental parameter. -/
theorem exists_parameter_multiple_of_ne_zero [IsAlgClosed K] (Q : Ideal (MvPolynomial (Fin n) K))
    [Q.IsPrime] (hQ : ringKrullDim (MvPolynomial (Fin n) K ⧸ Q) ≤ 1)
    (g : Polynomial K →ₐ[K] (MvPolynomial (Fin n) K ⧸ Q))
    (b : MvPolynomial (Fin n) K ⧸ Q) (hb : b ≠ 0) :
    ∃ a : Polynomial K, a ≠ 0 ∧ b ∣ g a := by
  let A := MvPolynomial (Fin n) K ⧸ Q
  let M : Submonoid A := (nonZeroDivisors (Polynomial K)).map g.toRingHom
  by_contra! h
  have hdisj : Disjoint (Ideal.span ({b} : Set A) : Set A) M := by
    apply Set.disjoint_left.mpr
    rintro _ hz ⟨r, hr, rfl⟩
    exact h r (nonZeroDivisors.ne_zero hr) (Ideal.mem_span_singleton.mp hz)
  obtain ⟨I, hI, hbe, hIs⟩ := Ideal.exists_le_prime_disjoint (Ideal.span {b}) M hdisj
  have hIb : b ∈ I := hbe (Ideal.subset_span (Set.mem_singleton b))
  have hI₀ : I ≠ ⊥ := fun hIeq => hb (Ideal.mem_bot.mp (hIeq ▸ hIb))
  have hIm : I.IsMaximal := isMaximal_of_prime_ne_bot_of_dim_le_one hQ I hI₀
  let e : MvPolynomial (Fin n) K →+* A := Ideal.Quotient.mk Q
  have hes : Function.Surjective e := Ideal.Quotient.mk_surjective
  have hIcomap : (I.comap e).IsMaximal := Ideal.comap_isMaximal_of_surjective e hes
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hIcomap
  obtain ⟨p, hp⟩ := hes (g Polynomial.X)
  let c := aeval x p
  have hpc : p - C c ∈ I.comap e := by
    rw [hx, mem_vanishingIdeal_singleton_iff]
    simp [c]
  have heq : e (p - C c) = g (Polynomial.X - Polynomial.C c) := by
    rw [map_sub, map_sub, hp]
    congr 1
    exact (g.commutes c).symm
  have hzI : g (Polynomial.X - Polynomial.C c) ∈ I := heq ▸ hpc
  have hzM : g (Polynomial.X - Polynomial.C c) ∈ M :=
    ⟨_, mem_nonZeroDivisors_of_ne_zero (Polynomial.X_sub_C_ne_zero _), rfl⟩
  exact (Set.disjoint_left.mp hIs) hzI hzM

/-- The function field of an affine curve is finite over the rational function
field defined by any injective polynomial parameter. -/
theorem exists_finite_fraction_map_of_curve [IsAlgClosed K] (Q : Ideal (MvPolynomial (Fin n) K))
    [Q.IsPrime] (hQ : ringKrullDim (MvPolynomial (Fin n) K ⧸ Q) ≤ 1)
    (g : Polynomial K →ₐ[K] (MvPolynomial (Fin n) K ⧸ Q)) (hg : Function.Injective g) :
    ∃ φ : FractionRing (Polynomial K) →+* FractionRing (MvPolynomial (Fin n) K ⧸ Q),
      φ.Finite ∧ ∀ p : Polynomial K, φ (algebraMap (Polynomial K) _ p) = algebraMap _ _ (g p) := by
  let R := Polynomial K
  let A := MvPolynomial (Fin n) K ⧸ Q
  let F := FractionRing R
  let E := FractionRing A
  let M : Submonoid A := (nonZeroDivisors R).map g.toRingHom
  have hMle : M ≤ nonZeroDivisors A := by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (fun hz => nonZeroDivisors.ne_zero hp (hg (hz.trans (map_zero _).symm)))
  have hM : ∀ b ∈ nonZeroDivisors A, ∃ a ∈ M, b ∣ a := by
    intro b hb
    obtain ⟨a, ha, ha'⟩ := exists_parameter_multiple_of_ne_zero Q hQ g b (nonZeroDivisors.ne_zero hb)
    exact ⟨g a, ⟨a, mem_nonZeroDivisors_of_ne_zero ha, rfl⟩, ha'⟩
  have : IsLocalization M E := (IsLocalization.iff_of_le_of_exists_dvd M _ hMle hM).mpr inferInstance
  let φ : F →+* E := IsLocalization.map E g.toRingHom (Submonoid.le_comap_map (nonZeroDivisors R))
  have hgt : g.toRingHom.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K R)
    have he : g.toRingHom.comp (algebraMap K R) = algebraMap K A :=
      RingHom.ext fun k => g.commutes k
    exact he.symm ▸ (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType K A))
  have hφ : φ.FiniteType := RingHom.finiteType_localizationPreserves g.toRingHom
    (nonZeroDivisors R) F E hgt
  let _ : Algebra F E := φ.toAlgebra
  have : Algebra.FiniteType F E := hφ
  have hf : Module.Finite F E := finite_of_finite_type_of_isJacobsonRing F E
  refine ⟨φ, hf, fun p => ?_⟩
  exact IsLocalization.map_eq _ _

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

/-- A polynomial that is nonconstant on a prime component induces an injective parameter map. -/
theorem injective_parameter_of_nonconstant [IsAlgClosed K] (Q : Ideal (MvPolynomial (Fin n) K))
    [Q.IsPrime] (f : MvPolynomial (Fin n) K) (hf : ∀ t : K, f - C t ∉ Q) :
    Function.Injective (Polynomial.aeval (R := K) (Ideal.Quotient.mk Q f)) := by
  apply (injective_iff_map_eq_zero (Polynomial.aeval (R := K) (Ideal.Quotient.mk Q f)).toRingHom).mpr
  intro p hp
  have hcomp : Polynomial.aeval (R := K) (Ideal.Quotient.mk Q f) =
      (Ideal.Quotient.mkₐ K Q).comp (Polynomial.aeval f) := by
    apply Polynomial.algHom_ext
    simp
  change (Polynomial.aeval (R := K) (Ideal.Quotient.mk Q f)) p = 0 at hp
  rw [hcomp] at hp
  have hp' : Ideal.Quotient.mk Q (Polynomial.aeval f p) = 0 := hp
  have hmem : p ∈ Q.comap (Polynomial.aeval f : Polynomial K →ₐ[K] _).toRingHom := by
    change Polynomial.aeval f p ∈ Q
    exact Ideal.Quotient.eq_zero_iff_mem.mp hp'
  rwa [contraction_eq_bot Q f hf, Ideal.mem_bot] at hmem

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

/-- Evaluation of a bivariate polynomial is complex-smooth in both coordinates. -/
theorem contDiff_eval_pair (P : Polynomial (Polynomial ℂ)) :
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

private theorem adjoin_scaled_primitive {F E : Type*} [Field F] [Field E] [Algebra F E]
    {x : E} {s : F} (hs : s ≠ 0) (hx : F⟮x⟯ = ⊤) :
    F⟮algebraMap F E s * x⟯ = ⊤ := by
  rw [eq_top_iff, ← hx, IntermediateField.adjoin_simple_le_iff]
  let B := F⟮algebraMap F E s * x⟯
  have h := B.mul_mem (B.algebraMap_mem s⁻¹)
    (IntermediateField.mem_adjoin_simple_self F (algebraMap F E s * x))
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hs, map_one, one_mul] at h

/-- A curve admits an integral primitive coordinate over any transcendental parameter.
Its monic equation is separable over the rational function field, and every regular
coordinate is a polynomial in the primitive coordinate after clearing a denominator. -/
theorem exists_primitive_presentation_of_curve [IsAlgClosed K] [CharZero K]
    (Q : Ideal (MvPolynomial (Fin n) K)) [Q.IsPrime]
    (hQ : ringKrullDim (MvPolynomial (Fin n) K ⧸ Q) ≤ 1)
    (g : Polynomial K →ₐ[K] (MvPolynomial (Fin n) K ⧸ Q)) (hg : Function.Injective g) :
    ∃ (a : MvPolynomial (Fin n) K ⧸ Q) (P : Polynomial (Polynomial K)),
      P.Monic ∧ (P.map (algebraMap (Polynomial K) (FractionRing (Polynomial K)))).Separable ∧
        (∀ p, Polynomial.eval₂ g.toRingHom a p = 0 ↔ P ∣ p) ∧
        ∀ b : MvPolynomial (Fin n) K ⧸ Q, ∃ d : Polynomial K, d ≠ 0 ∧
          ∃ p : Polynomial (Polynomial K), Polynomial.eval₂ g.toRingHom a p = g d * b := by
  let R := Polynomial K
  let A := MvPolynomial (Fin n) K ⧸ Q
  let F := FractionRing R
  let E := FractionRing A
  obtain ⟨φ, hφ, hφg⟩ := exists_finite_fraction_map_of_curve Q hQ g hg
  let _ : Algebra R A := g.toRingHom.toAlgebra
  let _ : Algebra F E := φ.toAlgebra
  let _ : Algebra R E := ((algebraMap A E).comp g.toRingHom).toAlgebra
  let _ : SMul A E := (inferInstance : Algebra A E).toSMul
  let _ : SMul R E := (inferInstance : Algebra R E).toSMul
  let _ : SMul F E := (inferInstance : Algebra F E).toSMul
  have : IsScalarTower R A E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R F E := IsScalarTower.of_algebraMap_eq fun p => (hφg p).symm
  have : Module.Finite F E := hφ
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hg
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element F E
  obtain ⟨b, c, hc, hbc⟩ := IsFractionRing.div_surjective A θ
  obtain ⟨d, hd, e, hde⟩ := exists_parameter_multiple_of_ne_zero Q hQ g c (nonZeroDivisors.ne_zero hc)
  let a₀ : A := e * b
  have haq : algebraMap A E a₀ = algebraMap F E (algebraMap R F d) * θ := by
    change algebraMap A E (e * b) = φ (algebraMap R F d) * θ
    rw [hφg, hde, ← hbc, map_mul, map_mul]
    have hc' := (IsFractionRing.injective A E).ne (nonZeroDivisors.ne_zero hc)
    rw [map_zero] at hc'
    change algebraMap A E e * algebraMap A E b =
      (algebraMap A E c * algebraMap A E e) * (algebraMap A E b / algebraMap A E c)
    rw [← mul_div_assoc]
    exact (eq_div_iff hc').mpr (by ring)
  have hprim₀ : F⟮algebraMap A E a₀⟯ = ⊤ := by
    rw [haq]
    exact adjoin_scaled_primitive (mt IsFractionRing.to_map_eq_zero_iff.mp hd) hθ
  obtain ⟨s, hs⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors R) (algebraMap A E a₀) (Algebra.IsSeparable.isIntegral F _)
  let a : A := g (s : R) * a₀
  have hae : algebraMap A E a = algebraMap R E (s : R) * algebraMap A E a₀ := by
    change algebraMap A E (g (s : R) * a₀) = _
    rw [map_mul]
    rfl
  have ha : IsIntegral R a := by
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom R A E) (IsFractionRing.injective A E)).mp
    change IsIntegral R (algebraMap A E a)
    rw [hae, ← Algebra.smul_def, ← Submonoid.smul_def]
    exact hs
  have hprim : F⟮algebraMap A E a⟯ = ⊤ := by
    rw [hae, IsScalarTower.algebraMap_apply R F E]
    exact adjoin_scaled_primitive (mt IsFractionRing.to_map_eq_zero_iff.mp (nonZeroDivisors.coe_ne_zero s))
      hprim₀
  let P := minpoly R a
  refine ⟨a, P, minpoly.monic ha, ?_, ?_, ?_⟩
  · rw [← minpoly.isIntegrallyClosed_eq_field_fractions F E ha]
    exact Algebra.IsSeparable.isSeparable F (algebraMap A E a)
  · intro p
    exact minpoly.isIntegrallyClosed_dvd_iff ha p
  · intro b
    have h := Algebra.adjoin_eq_top_of_primitive_element (Algebra.IsSeparable.isIntegral F
      (algebraMap A E a)).isAlgebraic hprim
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at h
    obtain ⟨p, hp⟩ := h (algebraMap A E b)
    obtain ⟨q, hq, p', hp'⟩ := exists_polynomial_multiple_in_base (R := R) p
    refine ⟨q, hq, p', (IsFractionRing.injective A E) ?_⟩
    change algebraMap A E (Polynomial.aeval a p') = algebraMap A E (algebraMap R A q * b)
    rw [← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_map_algebraMap F, hp',
      map_mul, Polynomial.aeval_C, hp, map_mul, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]

private noncomputable def planeEval {K : Type*} [Field K] (t z : K) :
    Polynomial (Polynomial K) →+* K :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom t) z

/-- Away from one denominator, a curve with a transcendental parameter is presented
by a monic separable equation and explicit rational coordinate maps. -/
theorem exists_plane_model_of_curve (Q : Ideal (MvPolynomial (Fin n) ℂ)) [Q.IsPrime]
    (hQ : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ Q) ≤ 1)
    (f : MvPolynomial (Fin n) ℂ) (hf : ∀ t : ℂ, f - C t ∉ Q) :
    ∃ (a : MvPolynomial (Fin n) ℂ) (P : Polynomial (Polynomial ℂ)) (d : Polynomial ℂ)
      (N : Fin n → Polynomial (Polynomial ℂ)),
      P.Monic ∧ (P.map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))).Separable ∧
      d ≠ 0 ∧
      (∀ x ∈ zeroLocus ℂ Q, (specializePolynomial P (aeval x f)).eval (aeval x a) = 0 ∧
        ∀ i, (specializePolynomial (N i) (aeval x f)).eval (aeval x a) = d.eval (aeval x f) * x i) ∧
      ∀ t z, (specializePolynomial P t).eval z = 0 → d.eval t ≠ 0 →
        let x : Fin n → ℂ := fun i => (specializePolynomial (N i) t).eval z / d.eval t
        x ∈ zeroLocus ℂ Q ∧ aeval x f = t ∧ aeval x a = z := by
  classical
  let R := Polynomial ℂ
  let A := MvPolynomial (Fin n) ℂ ⧸ Q
  let π : MvPolynomial (Fin n) ℂ →+* A := Ideal.Quotient.mk Q
  let g : R →ₐ[ℂ] A := Polynomial.aeval (π f)
  have hg_C (k : ℂ) : g (Polynomial.C k) = π (C k) := by
    change Polynomial.aeval (π f) (Polynomial.C k) = _
    rw [Polynomial.aeval_C]
    rfl
  obtain ⟨a₀, P, hP, hsep, hker, hgen⟩ := exists_primitive_presentation_of_curve Q hQ g
    (injective_parameter_of_nonconstant Q f hf)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := Q) a₀
  have ha' : π a = a₀ := ha
  let B := AdjoinRoot P
  let F : B →+* A := AdjoinRoot.lift g.toRingHom a₀ ((hker P).mpr dvd_rfl)
  have hF_C (r : R) : F (AdjoinRoot.of P r) = g r := AdjoinRoot.lift_of _
  have hF_N (p : Polynomial R) : F (AdjoinRoot.mk P p) = p.eval₂ g.toRingHom a₀ :=
    AdjoinRoot.lift_mk _ _
  have hF_inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro y hy
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [AdjoinRoot.mk_eq_zero]
    exact (hker p).mp ((hF_N p).symm.trans hy)
  choose dᵢ hdᵢ Nᵢ hNᵢ using fun i : Fin n => hgen (π (X i))
  let d : R := ∏ i, dᵢ i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hdᵢ i)
  let c (i : Fin n) : R := ∏ j ∈ Finset.univ.erase i, dᵢ j
  have hc (i : Fin n) : c i * dᵢ i = d := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  let N (i : Fin n) : Polynomial R := Polynomial.C (c i) * Nᵢ i
  have hN (i : Fin n) : (N i).eval₂ g.toRingHom a₀ = g d * π (X i) := by
    dsimp only [N]
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, hNᵢ]
    change g (c i) * (g (dᵢ i) * π (X i)) = _
    rw [← mul_assoc, ← map_mul, hc]
  let b := AdjoinRoot.of P d
  let S := Localization.Away b
  let T := Localization.Away (F b)
  let θ : S →+* T := IsLocalization.Away.map S T F b
  have hθ (y : B) : θ (algebraMap B S y) = algebraMap A T (F y) :=
    IsLocalization.map_eq _ _
  have hθinj : Function.Injective θ := (IsLocalization.Away.map_injective_iff T F b).mpr
    (fun y hy => ⟨0, by rw [hF_inj (hy.trans F.map_zero.symm), mul_zero]⟩)
  have hθsurj : Function.Surjective θ := by
    apply (IsLocalization.Away.map_surjective_iff S T F b).mpr
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := Q) y
    change ∃ u : B, ∃ r : ℕ, F u = F b ^ r * π p
    induction p using MvPolynomial.induction_on with
    | C k =>
      refine ⟨AdjoinRoot.of P (Polynomial.C k), 0, ?_⟩
      simp [hF_C, hg_C]
    | add p q hp hq =>
      obtain ⟨u, r, hu⟩ := hp
      obtain ⟨v, s, hv⟩ := hq
      refine ⟨b ^ s * u + b ^ r * v, r + s, ?_⟩
      simp only [map_add, map_mul, map_pow, hu, hv, pow_add]
      ring
    | mul_X p i hp =>
      obtain ⟨u, r, hu⟩ := hp
      refine ⟨u * AdjoinRoot.mk P (N i), r + 1, ?_⟩
      simp only [map_mul, hF_N, hN, hu, pow_succ, show F b = g d from hF_C d]
      ring
  let e := RingEquiv.ofBijective θ ⟨hθinj, hθsurj⟩
  have hF_root : F (AdjoinRoot.root P) = a₀ := AdjoinRoot.lift_root _
  have parametrizes (μ : A →+* ℂ) (t z : ℂ)
      (hμ : ∀ r, μ (g r) = (Polynomial.evalRingHom t) r) (hz : μ a₀ = z)
      (p : Polynomial R) : μ (p.eval₂ g.toRingHom a₀) = planeEval t z p := by
    rw [Polynomial.hom_eval₂, hz]
    change p.eval₂ (μ.comp g.toRingHom) z = p.eval₂ (Polynomial.evalRingHom t) z
    have he : μ.comp g.toRingHom = Polynomial.evalRingHom t := RingHom.ext hμ
    rw [he]
  refine ⟨a, P, d, N, hP, hsep, hd, ?_, ?_⟩
  · intro x hx
    let μ : A →+* ℂ := Ideal.Quotient.lift Q (aeval x).toRingHom
      (fun p hp => (mem_zeroLocus_iff.mp hx) p hp)
    have hμp (p : MvPolynomial (Fin n) ℂ) : μ (π p) = aeval x p :=
      Ideal.Quotient.lift_mk _ _ _
    let t : ℂ := aeval x f
    let z : ℂ := aeval x a
    have hμ (r : R) : μ (g r) = (Polynomial.evalRingHom t) r := by
      have he : μ.comp g.toRingHom = Polynomial.evalRingHom t := by
        apply Polynomial.ringHom_ext
        · intro k
          change μ (g (Polynomial.C k)) = _
          simp [hg_C, hμp]
        · change μ (Polynomial.aeval (R := ℂ) (π f) Polynomial.X) = _
          rw [Polynomial.aeval_X, hμp]
          simp [t]
      exact DFunLike.congr_fun he r
    have hz : μ a₀ = z := ha' ▸ hμp a
    have hP₀ := parametrizes μ t z hμ hz P
    rw [(hker P).mpr dvd_rfl, map_zero] at hP₀
    refine ⟨?_, fun i => ?_⟩
    · simpa [specializePolynomial, Polynomial.eval_map, planeEval, t, z] using hP₀.symm
    · have hi := parametrizes μ t z hμ hz (N i)
      rw [hN, map_mul, hμ, hμp, MvPolynomial.aeval_X] at hi
      simpa [specializePolynomial, Polynomial.eval_map, planeEval, t, z] using hi.symm
  · intro t z htz hdv
    have htz' : P.eval₂ (Polynomial.evalRingHom t) z = 0 := by
      simpa [specializePolynomial, Polynomial.eval_map] using htz
    let point : B →+* ℂ := AdjoinRoot.lift (Polynomial.evalRingHom t) z htz'
    have hunit : IsUnit (point b) := isUnit_iff_ne_zero.mpr (by
      change AdjoinRoot.lift (Polynomial.evalRingHom t) z htz' (AdjoinRoot.of P d) ≠ 0
      rwa [AdjoinRoot.lift_of])
    let ρ : S →+* ℂ := IsLocalization.Away.lift b hunit
    let μ : A →+* ℂ := ρ.comp (e.symm.toRingHom.comp (algebraMap A T))
    have hμ (y : B) : μ (F y) = point y := by
      change ρ (e.symm (algebraMap A T (F y))) = point y
      rw [← hθ y]
      change ρ (e.symm (e (algebraMap B S y))) = point y
      rw [e.symm_apply_apply]
      exact IsLocalization.Away.lift_eq _ _ _
    have hμ_g (r : R) : μ (g r) = Polynomial.evalRingHom t r := by
      rw [← hF_C, hμ]
      exact AdjoinRoot.lift_of _
    have hμ_a : μ a₀ = z := by rw [← hF_root, hμ]; exact AdjoinRoot.lift_root _
    let x : Fin n → ℂ := fun i => μ (π (X i))
    have hμx : μ.comp π = (aeval x).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro k
        change μ (π (C k)) = aeval x (C k)
        rw [← hg_C, hμ_g]
        simp
      · intro i
        simp [x]
    have hxeq (i : Fin n) : x i = (specializePolynomial (N i) t).eval z / d.eval t := by
      apply (eq_div_iff hdv).mpr
      have hi := parametrizes μ t z hμ_g hμ_a (N i)
      rw [hN, map_mul, hμ_g] at hi
      simpa [specializePolynomial, Polynomial.eval_map, planeEval, x, mul_comm] using hi
    change (fun i => (specializePolynomial (N i) t).eval z / d.eval t) ∈ zeroLocus ℂ Q ∧
      _ ∧ _
    rw [← funext hxeq]
    refine ⟨mem_zeroLocus_iff.mpr (fun p hp => ?_), ?_, ?_⟩
    · have he := DFunLike.congr_fun hμx p
      change μ (π p) = aeval x p at he
      rw [show π p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero] at he
      exact he.symm
    · have he := DFunLike.congr_fun hμx f
      change μ (π f) = aeval x f at he
      have ht := hμ_g Polynomial.X
      rw [show g Polynomial.X = π f from Polynomial.aeval_X _, he] at ht
      simpa using ht
    · have he := DFunLike.congr_fun hμx a
      change μ (π a) = aeval x a at he
      rw [← he, ha', hμ_a]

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

/-- All roots of a generically separable polynomial family are simple after
excluding the roots of one nonzero parameter polynomial. -/
theorem exists_simple_parameters_of_separable (P : Polynomial (Polynomial ℂ))
    (hsep : (P.map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))).Separable) :
    ∃ g : Polynomial ℂ, g ≠ 0 ∧
      ∀ a, g.eval a ≠ 0 → ∀ b, (specializePolynomial P a).eval b = 0 →
        (specializePolynomial P a).derivative.eval b ≠ 0 := by
  obtain ⟨A, B, g, hg, h⟩ := exists_bezout_multiple_of_separable P hsep
  refine ⟨g, hg, ?_⟩
  intro a ha b h0 h1
  have he := congrArg (fun Q : Polynomial (Polynomial ℂ) => (specializePolynomial Q a).eval b) h
  simp only [specializePolynomial, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C, ← Polynomial.derivative_map,
    Polynomial.coe_evalRingHom] at he
  change (specializePolynomial A a).eval b * (specializePolynomial P a).eval b +
    (specializePolynomial B a).eval b * (specializePolynomial P a).derivative.eval b = g.eval a at he
  rw [h0, h1, mul_zero, mul_zero, add_zero] at he
  exact ha he.symm

/-- A monic polynomial separable over the rational function field gives a finite
covering on the complement of a finite set of parameters. -/
theorem exists_cover_of_separable (P : Polynomial (Polynomial ℂ)) (hP : P.Monic)
    (hsep : (P.map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))).Separable) :
    ∃ g : Polynomial ℂ, g ≠ 0 ∧ IsCoveringMapOn (rootProjection P) {a | g.eval a ≠ 0} := by
  obtain ⟨g, hg, hsimple⟩ := exists_simple_parameters_of_separable P hsep
  exact ⟨g, hg, isCoveringMapOn_rootProjection P hP _ hsimple⟩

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

/-- Within a path-connected covering base one can reach any parameter by a lifted path. -/
theorem exists_joined_of_isPathConnected {E : Type*} [TopologicalSpace E]
    (p : E → ℂ) {V : Set ℂ} (hV : IsPathConnected V)
    (hcover : IsCoveringMapOn p V) {x : E} {a : ℂ} (hx : p x ∈ V) (ha : a ∈ V) :
    ∃ y, p y = a ∧ JoinedIn (p ⁻¹' V) x y := by
  have := isPathConnected_iff_pathConnectedSpace.mp hV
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

/-- A sheet reached from the initial point over the punctured half-plane reaches
every parameter in that half-plane by a lifted path. -/
theorem exists_joined_over_rightHalfPlane_sdiff {E : Type*} [TopologicalSpace E]
    (p : E → ℂ) {s : Set ℂ} (hs : s.Finite)
    (hcover : IsCoveringMapOn p ({z : ℂ | 0 < z.re} \ s)) {x : E} {a : ℂ}
    (hx : p x ∈ {z : ℂ | 0 < z.re} \ s) (ha : a ∈ {z : ℂ | 0 < z.re} \ s) :
    ∃ y, p y = a ∧ JoinedIn (p ⁻¹' ({z : ℂ | 0 < z.re} \ s)) x y :=
  exists_joined_of_isPathConnected p (isPathConnected_rightHalfPlane_sdiff hs) hcover hx ha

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
