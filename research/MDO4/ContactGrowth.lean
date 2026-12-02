import MDO4.ContactFiber
import MDO4.HalfPlaneLimit
import MDO4.ContactContinuation
import MDO4.Repeated

/-! Polynomial coordinates for the six-parameter spectral chart, together
with finite-contact growth on a connected fiber at positive excess. -/

namespace OMA.MDO4.ContactGrowth

open scoped BigOperators Topology
open Set Filter ProductCone MvPolynomial

abbrev Params := Fin 6 → ℂ
abbrev Poly := MvPolynomial (Fin 6) ℂ

def nodeIndex (i : Fin 4) : Fin 6 := i.castLE (by decide)

/-- The complex matching in the canonical order of retained rows. -/
noncomputable def matching (s : ProductCone.Perm) : Poly :=
  X (nodeIndex (s 0)) * (1 + X (nodeIndex (s 1))) * (X 4 + X 5 * X (nodeIndex (s 2)))

noncomputable def centered (p s : ProductCone.Perm) : Poly := matching s-matching p

noncomputable def excess (U : unitary (Matrix Label Label ℂ)) (p : ProductCone.Perm) : Poly :=
  ∑ s, C (weight U s : ℂ) * centered p s

theorem eval_matching (x : Params) (s : ProductCone.Perm) :
    aeval x (matching s) = ContactFiber.matchingScore (x ∘ nodeIndex) (x 4) (x 5) s := by
  simp [matching,ContactFiber.matchingScore,ContactFiber.value]

theorem eval_excess (x : Params) (U : unitary (Matrix Label Label ℂ)) (p : ProductCone.Perm) :
    (aeval x (excess U p)).re = ∑ s, weight U s * (aeval x (centered p s)).re := by
  simp [excess,Complex.mul_re]

/-- A finite spectral chart point is realized by an actual complex
rank-at-most-two matrix with exactly the prescribed 24 products. -/
theorem matching_realization (x : Params) : ∃ A : Mat, A.rank ≤ 2 ∧
    ∀ s : ProductCone.Perm, products A s = aeval x (matching s) := by
  let L : Matrix Label (Fin 2) ℂ := !![0,1; 1,1; x 4,x 5; 1,0]
  let R : Matrix (Fin 2) Label ℂ := Matrix.of ![fun _ => 1,x ∘ nodeIndex]
  let A : Mat := Matrix.of ![x ∘ nodeIndex,fun i => 1+x (nodeIndex i),
    fun i => x 4+x 5*x (nodeIndex i),fun _ => 1]
  have hA : A = L*R := by
    ext i j
    fin_cases i <;> simp [A,L,R,Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨A,hA ▸ (Matrix.rank_mul_le_left L R).trans L.rank_le_width,?_⟩
  intro s
  rw [products,Fin.prod_univ_four,eval_matching]
  change (_*_*_*1 : ℂ) = _
  rw [mul_one]
  rfl

/-- The complete list of centered polynomials separates every chart point
with distinct nodes and a nonzero functional. -/
theorem centered_separates (x : Params) (p : ProductCone.Perm)
    (hc : Function.Injective (x ∘ nodeIndex)) (hf : x 4 ≠ 0 ∨ x 5 ≠ 0)
    (y : Params) (h : ∀ s, aeval y (centered p s) = aeval x (centered p s)) : y = x := by
  have he := ContactFiber.matching_differences_determine_spectrum (x ∘ nodeIndex)
    (y ∘ nodeIndex) hc (x 4) (x 5) (y 4) (y 5) hf (fun s t => by
      have hs := h s
      have ht := h t
      simp only [centered,map_sub,eval_matching] at hs ht
      linear_combination ht-hs)
  obtain ⟨he,ha,hb⟩ := he
  funext i
  fin_cases i
  · exact (congrFun he 0).symm
  · exact (congrFun he 1).symm
  · exact (congrFun he 2).symm
  · exact (congrFun he 3).symm
  · exact ha.symm
  · exact hb.symm

/-- Real height differences at finite spectral parameters. -/
noncomputable def height (p s : ProductCone.Perm) (x : Params) := (aeval x (centered p s)).re

private theorem chart_functional (x : Params) (s : ProductCone.Perm) :
    DenseNodes.coordinateFunctional ![(x 4).re,-(x 4).im,(x 5).re,-(x 5).im]
        (DenseNodes.liftedVertex 0 1 2 (x ∘ nodeIndex) s) = (aeval x (matching s)).re := by
  let P := x (nodeIndex (s 0)) * (1+x (nodeIndex (s 1)))
  let Q := P*x (nodeIndex (s 2))
  have he : aeval x (matching s) = x 4*P+x 5*Q := by
    rw [eval_matching]
    change P*(x 4+x 5*x (nodeIndex (s 2))) = _
    dsimp only [Q]
    ring
  change DenseNodes.coordinateFunctional _ (P,Q) = _
  rw [DenseNodes.coordinate_apply,he]
  simp [Complex.add_re,Complex.mul_re]
  ring

/-- Every finite strict failure has distinct nodes and a nonzero
functional, as required for the fiber separation argument. -/
theorem regular_of_failure (U : unitary (Matrix Label Label ℂ)) (p : ProductCone.Perm)
    (x : Params) (hn : ∀ s, height p s x ≤ 0) (hp : 0 < (aeval x (excess U p)).re) :
    Function.Injective (x ∘ nodeIndex) ∧ (x 4 ≠ 0 ∨ x 5 ≠ 0) := by
  have hm : ∑ s, weight U s = 1 :=
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U
  have hstrict := hp
  simp only [eval_excess,centered,map_sub,Complex.sub_re,mul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_mul,hm,one_mul,sub_pos] at hstrict
  constructor
  · intro i j he
    by_contra hij
    obtain ⟨s,hs⟩ := Repeated.support_of_repeated_nodes (by decide : Fintype.card Label = 4)
      U 0 1 2 (by decide) (by decide) (by decide) (x ∘ nodeIndex) i j hij he
      (DenseNodes.coordinateFunctional ![(x 4).re,-(x 4).im,(x 5).re,-(x 5).im])
    simp only [chart_functional] at hs
    have hmax := hn s
    simp only [height,centered,map_sub,Complex.sub_re,sub_nonpos] at hmax
    exact (not_lt_of_ge (hs.trans hmax)) hstrict
  · by_contra! he
    simp [eval_matching,ContactFiber.matchingScore,ContactFiber.value,he.1,he.2] at hstrict

private theorem continuous_height (p s : ProductCone.Perm) : Continuous (height p s) := by
  change Continuous (fun x : Params => (aeval x (centered p s)).re)
  simp only [centered,map_sub,eval_matching,ContactFiber.matchingScore,ContactFiber.value,
    Function.comp_apply]
  fun_prop

noncomputable def contacts (p : ProductCone.Perm) (x : Params) : Finset ProductCone.Perm := by
  classical
  exact Finset.univ.filter fun s => height p s x = 0

@[simp] theorem mem_contacts (p s : ProductCone.Perm) (x : Params) :
    s ∈ contacts p x ↔ height p s x = 0 := by classical simp [contacts]

/-- The first zero of the largest previously nonmaximal height adds a
finite contact and keeps every old one. -/
theorem gain_on_preconnected_fiber (U : unitary (Matrix Label Label ℂ)) (p : ProductCone.Perm)
    (x : Params) (Y : Set Params) (hY : IsPreconnected Y) (hx : x ∈ Y)
    (hmax : ∀ s, height p s x ≤ 0)
    (hfixed : ∀ y ∈ Y, ∀ s ∈ contacts p x, height p s y = 0)
    (hpos : ∀ y ∈ Y, 0 < (aeval y (excess U p)).re)
    (hout : ∃ b ∈ Y, ∃ s ∉ contacts p x, 0 ≤ height p s b) :
    ∃ y ∈ Y, (∀ s, height p s y ≤ 0) ∧ 0 < (aeval y (excess U p)).re ∧
      contacts p x ⊂ contacts p y := by
  classical
  obtain ⟨b,hb,i,hi,hip⟩ := hout
  let S := (contacts p x)ᶜ
  have hS : S.Nonempty := ⟨i,Finset.mem_compl.mpr hi⟩
  let F (z : Params) := S.sup' hS fun s => height p s z
  have hc : ContinuousOn F Y := ContinuousOn.finset_sup'_apply hS
    (fun s _ => (continuous_height p s).continuousOn)
  have ha : F x ≤ 0 := Finset.sup'_le _ _ fun s _ => hmax s
  have hb' : 0 ≤ F b := hip.trans (Finset.le_sup' (s := S) (fun s => height p s b)
    (Finset.mem_compl.mpr hi))
  obtain ⟨y,hy,he⟩ := hY.intermediate_value₂ hx hb hc
    (continuousOn_const (c := (0 : ℝ))) ha hb'
  have upper (s) (hs : s ∈ S) : height p s y ≤ 0 :=
    (Finset.le_sup' (s := S) (fun j => height p j y) hs).trans_eq he
  obtain ⟨j,hj,heq⟩ := S.exists_mem_eq_sup' hS (fun s => height p s y)
  have hold : contacts p x ⊆ contacts p y := fun s hs => (mem_contacts p _ _).mpr (hfixed y hy s hs)
  refine ⟨y,hy,?_,hpos y hy,hold,?_⟩
  · intro s
    by_cases hs : s ∈ contacts p x
    · exact (hfixed y hy s hs).le
    · exact upper s (Finset.mem_compl.mpr hs)
  · intro hback
    exact Finset.mem_compl.mp hj (hback ((mem_contacts p _ _).mpr (heq.symm.trans he)))

/-- A cofinite complex coordinate image includes a strictly positive real
value. This supplies the crossing endpoint on a connected fiber. -/
theorem positive_real_of_cofinite {X : Type*} {Y : Set X} {f : X → ℂ}
    (h : (f '' Y)ᶜ.Finite) : ∃ b ∈ Y, 0 < (f b).re := by
  have hi := (Ioi_infinite (0 : ℝ)).image Complex.ofReal_injective.injOn
  obtain ⟨z,⟨r,hr,rfl⟩,hn⟩ := hi.exists_notMem_finite h
  obtain ⟨b,hb,he⟩ := (show (r : ℂ) ∈ f '' Y from not_not.mp hn)
  exact ⟨b,hb,he ▸ hr⟩

/-- With at most five contacts one can keep the complex excess and all
old differences fixed on a prime component through the violating point.
An additional coordinate takes a strictly positive real part there. -/
theorem fixed_excess_component (U : unitary (Matrix Label Label ℂ)) (p : ProductCone.Perm)
    (x : Params) (hc : Function.Injective (x ∘ nodeIndex)) (hf : x 4 ≠ 0 ∨ x 5 ≠ 0)
    (hcard : (contacts p x).card ≤ 5) :
    ∃ P : Ideal Poly, P.IsPrime ∧ x ∈ zeroLocus ℂ P ∧
      (∀ y ∈ zeroLocus ℂ P, aeval y (excess U p) = aeval x (excess U p)) ∧
      (∀ y ∈ zeroLocus ℂ P, ∀ s ∈ contacts p x, height p s y = 0) ∧
      ∃ b ∈ zeroLocus ℂ P, ∃ s ∉ contacts p x, 0 < height p s b := by
  classical
  let S := (contacts p x).erase p
  let e : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  let f : Fin (S.card+1) → Poly := Fin.lastCases (excess U p) fun i => centered p (e.symm i).1
  have hp : p ∈ contacts p x := (mem_contacts p p x).mpr (by simp [height,centered])
  have hsize : S.card+1 < 6 := by
    dsimp [S]
    rw [Finset.card_erase_of_mem hp]
    omega
  obtain ⟨P,hP,hPx,i,hcof⟩ := ContactContinuation.exists_cofinite_coordinate_on_fiber
    f (centered p) x hsize (centered_separates x p hc hf)
  have hx : x ∈ zeroLocus ℂ P := fun g hg => (mem_vanishingIdeal_singleton_iff x g).mp (hPx.le hg)
  have fix (y : Params) (hy : y ∈ zeroLocus ℂ P) :
      ∀ j, aeval y (f j) = aeval x (f j) :=
    (ContactContinuation.mem_zeroLocus_fiberIdeal f x y).mp (fun g hg => hy g (hP.le hg))
  have hexcess (y : Params) (hy : y ∈ zeroLocus ℂ P) := fix y hy (Fin.last S.card)
  have hold (y : Params) (hy : y ∈ zeroLocus ℂ P) (s : ProductCone.Perm) (hs : s ∈ contacts p x) :
      height p s y = 0 := by
    by_cases he : s = p
    · simp [he,height,centered]
    · let j : S := ⟨s,Finset.mem_erase.mpr ⟨he,hs⟩⟩
      have hj := fix y hy (e j).castSucc
      have h' : aeval y (centered p s) = aeval x (centered p s) := by
        simpa [f,j] using hj
      exact (congrArg Complex.re h').trans ((mem_contacts p s x).mp hs)
  obtain ⟨b,hb,hi⟩ := positive_real_of_cofinite hcof
  refine ⟨P,hP.isPrime,hx,?_,hold,b,hb,i,?_,hi⟩
  · simpa [f] using hexcess
  · exact fun hs => (ne_of_gt hi) (hold b hb i hs)

/-- A finite spectral sheet above a far right half-plane with its complex
excess as base coordinate contains a positive real height difference. -/
theorem positive_height_on_sheet (U : unitary (Matrix Label Label ℂ)) (p : ProductCone.Perm)
    (y : ℂ → Params) (R : ℝ)
    (hd : ∀ i, DifferentiableOn ℂ (fun z => y z i) HalfPlanePick.right)
    (hbase : ∀ z ∈ HalfPlanePick.right, aeval (y z) (excess U p) = (R : ℂ)+z) :
    ∃ z ∈ HalfPlanePick.right, ∃ s, 0 < height p s (y z) := by
  by_contra! h
  let d s z := aeval (y z) (centered p s)
  have hd' (s) : DifferentiableOn ℂ (d s) HalfPlanePick.right := by
    change DifferentiableOn ℂ (fun z => aeval (y z) (centered p s)) _
    simp only [centered,map_sub,eval_matching,ContactFiber.matchingScore,ContactFiber.value,
      Function.comp_apply]
    fun_prop (disch := exact hd _)
  have hn (s z) (hz : z ∈ HalfPlanePick.right) : (d s z).re ≤ 0 := h z hz s
  have hlift (n : ℕ) : ∃ A : Mat, A.rank ≤ 2 ∧
      ∀ s, products A s-products A p = d s (HalfPlaneLimit.level n) := by
    obtain ⟨A,hA,he⟩ := matching_realization (y (HalfPlaneLimit.level n))
    exact ⟨A,hA,fun s => by simp [d,centered,he]⟩
  have hm (n : ℕ) : (∑ s, weight U s * (d s (HalfPlaneLimit.level n)).re / HalfPlaneLimit.level n) =
      1 + R * (1/((n : ℝ)+1)) := by
    have hz : (HalfPlaneLimit.level n : ℂ) ∈ HalfPlanePick.right :=
      show 0 < (n : ℝ)+1 by positivity
    dsimp only [d]
    rw [← Finset.sum_div,← eval_excess,hbase _ hz]
    simp only [HalfPlaneLimit.level,Complex.add_re,Complex.ofReal_re]
    field_simp
    ring
  have lim : Filter.Tendsto (fun n => ∑ s, weight U s * (d s (HalfPlaneLimit.level n)).re /
      HalfPlaneLimit.level n) Filter.atTop (𝓝 1) := by
    simp_rw [hm]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := R)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
  have himp := HalfPlaneLimit.half_plane_mean_nonpositive U d p hd' hn hlift 1 lim
  linarith

/-- Increasing the contact set at each failure with fewer than seven
contacts suffices to reach seven while leaving the failure predicate fixed. -/
theorem reach_seven {X I : Type*} (S : X → Finset I) (bad : X → Prop)
    (grow : ∀ x, bad x → (S x).card < 7 → ∃ y, bad y ∧ S x ⊂ S y)
    (start : ∃ x, bad x) : ∃ y, bad y ∧ 7 ≤ (S y).card := by
  obtain ⟨x,hx⟩ := start
  suffices aux : ∀ k x, 7-(S x).card = k → bad x → ∃ y, bad y ∧ 7 ≤ (S y).card by
    exact aux _ x rfl hx
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro z hk hz
    by_cases hseven : 7 ≤ (S z).card
    · exact ⟨z,hz,hseven⟩
    obtain ⟨y,hy,hs⟩ := grow z hz (by omega)
    have hc := Finset.card_lt_card hs
    exact ih _ (by omega : 7-(S y).card < k) y rfl hy

end OMA.MDO4.ContactGrowth
