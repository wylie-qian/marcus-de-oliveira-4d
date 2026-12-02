import MDO4.SixRow96ChartGeometry

/-! Transfer the chart signs to all positive coefficients in the genuine CCF caps. -/
namespace OMA.MDO4.SixRow96Scalar

open scoped BigOperators Matrix Polynomial Topology
open Filter Set
open SixRow96ChartGeometry (Vec cap Capped Generic)
open SixRow96Radial (axes terms moving radial wTable value_wTable)
open CrossedScalePolynomial (scale)
open SectionPolynomial (value)
open BlockGapCoordinates (ordinaryCost expectation exceptional)
open SpectralOrbit (Unitary4)

private def ccfAxes : Fin 3 ↪ Fin 13 := ⟨![9,3,4],by decide +kernel⟩

private theorem ccf (U : Unitary4) (x : Vec) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional)
    (r : Fin 24) (f : Fin 3 ↪ Fin 6) (hf : ∀ i, ContactOrbitData.axis r (ccfAxes i) = axes (f i)) :
    0 < cap (x (f 1)) (x (f 2)) (x (f 0)) := by
  let V := BudgetSymmetry.stabilizerUnitary r U
  have h := SectionEmbedding.restrict_budget U r ccfAxes axes f hf x hx hc
  rw [Fin.sum_univ_three] at h
  change x (f 0)*ordinaryCost (weight V) 9+x (f 1)*ordinaryCost (weight V) 3+
    x (f 2)*ordinaryCost (weight V) 4 < -expectation (weight V) exceptional at h
  exact FiveChamberCosts.ccf_pos V (hx _) (hx _) (hx _) h

/-- All three crossed coordinates have their compatible two-singleton caps. -/
theorem caps_of_budget (U : Unitary4) (x : Vec) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) : Capped x :=
  ⟨ccf U x hx hc 8 ⟨![3,1,2],by decide +kernel⟩ (by decide +kernel),
   ccf U x hx hc 0 ⟨![4,0,1],by decide +kernel⟩ (by decide +kernel),
   ccf U x hx hc 2 ⟨![5,0,2],by decide +kernel⟩ (by decide +kernel)⟩

private theorem cap_scale {a b d t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hp : 0 < cap a b d) : 0 < cap a b (t*d) := by
  have hs := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht₁)
    (mul_nonneg (add_nonneg zero_le_one ha) (add_nonneg zero_le_one hb))) (mul_pos ht hp)
  unfold cap at hs ⊢
  linarith only [show (1-t)*((1+a)*(1+b))+t*((1+a)*(1+b)+d*(1-a*b)) =
    (1+a)*(1+b)+(t*d)*(1-a*b) by ring,hs]

theorem caps_scale (x : Vec) (hx : ∀ i, 0 ≤ x i) (hc : Capped x) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    Capped (scale moving x t) := by
  change 0 < cap (x 1) (x 2) (t*x 3) ∧ 0 < cap (x 0) (x 1) (t*x 4) ∧ 0 < cap (x 0) (x 2) (t*x 5)
  exact ⟨cap_scale (hx 1) (hx 2) ht ht₁ hc.1, cap_scale (hx 0) (hx 1) ht ht₁ hc.2.1,
    cap_scale (hx 0) (hx 2) ht ht₁ hc.2.2⟩

theorem scale_positive (x : Vec) (hx : ∀ i, 0 < x i) {t : ℝ} (ht : 0 < t) : ∀ i, 0 < scale moving x t i := by
  intro i
  unfold scale
  split <;> first | exact mul_pos ht (hx i) | exact hx i

private def swap (s : Fin 2) : Fin 6 ↪ Fin 6 :=
  ![⟨![1,0,2,5,4,3],by decide +kernel⟩,⟨![0,2,1,3,5,4],by decide +kernel⟩] s

private def swapSmall (s : Fin 2) : Equiv.Perm (Fin 3) := ![Equiv.swap 0 1,Equiv.swap 1 2] s

private theorem swap_single (s : Fin 2) (i : Fin 3) : swap s (Fin.castAdd 3 i) = Fin.castAdd 3 (swapSmall s i) := by
  revert s i
  decide +kernel

private theorem swap_scale {R : Type*} [CommRing R] (s : Fin 2) (x : Fin 6 → R) (t : R) :
    scale moving (x ∘ swap s) t = scale moving x t ∘ swap s := by
  have h : ∀ i, swap s i ∈ moving ↔ i ∈ moving := by revert s; decide +kernel
  funext i
  simp [scale,Function.comp_apply,h]

private def pack (t : SectionPolynomial.Term 6) : ℤ × List ℕ := (t.coefficient,List.ofFn t.powers)

private theorem pack_injective : Function.Injective pack := by
  rintro ⟨a,p⟩ ⟨b,q⟩ h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  obtain rfl := List.ofFn_injective h₂
  obtain rfl := h₁
  rfl

private def permuteTable (s : Fin 2) (l : List (SectionPolynomial.Term 6)) : List (SectionPolynomial.Term 6) :=
  l.map fun t => ⟨t.coefficient,t.powers ∘ swap s⟩

private theorem involutive_swap (s : Fin 2) (i : Fin 6) : swap s (swap s i) = i := by
  revert s i
  decide +kernel

private theorem lift_permute (s : Fin 2) (l : List (SectionPolynomial.Term 6)) :
    SectionEmbedding.liftTable (swap s) l = permuteTable s l := by
  unfold SectionEmbedding.liftTable permuteTable
  congr 1
  funext t
  congr 1
  funext j
  change (∑ i : Fin 6, if swap s i = j then t.powers i else 0) = t.powers (swap s j)
  rw [Finset.sum_eq_single (swap s j)]
  · rw [if_pos (involutive_swap s j)]
  · intro i _ hn
    have hNe : swap s i ≠ j := fun hh => hn ((involutive_swap s i).symm.trans (congrArg (swap s).toFun hh))
    exact if_neg hNe
  · simp

set_option maxRecDepth 33000 in
set_option maxHeartbeats 0 in
private theorem permuted_swap (s : Fin 2) : ((permuteTable s terms).map pack).isPerm (terms.map pack) = true := by
  fin_cases s <;> decide +kernel

private theorem value_perm {R : Type*} [CommRing R] (x : Fin 6 → R)
    {a b : List (SectionPolynomial.Term 6)} (h : a.Perm b) : value x a = value x b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [value,ih]
  | swap => simp only [value]; ac_rfl
  | trans _ _ ha hb => exact ha.trans hb

private theorem swap_value {R : Type*} [CommRing R] (s : Fin 2) (x : Fin 6 → R) :
    value (x ∘ swap s) terms = value x terms := by
  rw [← SectionEmbedding.value_lift (swap s) (swap s).injective,lift_permute]
  apply value_perm x
  exact (List.map_perm_map_iff pack_injective).1 (List.isPerm_iff.mp (permuted_swap s))

private theorem swap_radial (s : Fin 2) (x : Vec) : radial (x ∘ swap s) = radial x := by
  change value (scale moving ((Polynomial.C : ℝ →+* ℝ[X]) ∘ (x ∘ swap s)) Polynomial.X) terms = _
  change value (scale moving (((Polynomial.C : ℝ →+* ℝ[X]) ∘ x) ∘ swap s) Polynomial.X) terms = _
  rw [swap_scale,swap_value]
  rfl

private theorem swap_w (s : Fin 2) (x : Vec) (k : Fin 5) : value (x ∘ swap s) (wTable k) = value x (wTable k) := by
  rw [value_wTable,value_wTable,swap_radial]

private theorem swap_generic (s : Fin 2) (x : Vec) (h : Generic x) : Generic (x ∘ swap s) := by
  intro i j hij
  simp only [Function.comp_apply,swap_single]
  exact h (swapSmall s i) (swapSmall s j) (fun he => hij ((swapSmall s).injective he))

private theorem cap_symm (a b d : ℝ) : cap a b d = cap b a d := by unfold cap; ring

private theorem swap_caps (s : Fin 2) (x : Vec) (h : Capped x) : Capped (x ∘ swap s) := by
  fin_cases s
  · change 0 < cap (x 0) (x 2) (x 5) ∧ 0 < cap (x 1) (x 0) (x 4) ∧ 0 < cap (x 1) (x 2) (x 3)
    exact ⟨h.2.2,by rw [cap_symm]; exact h.2.1,h.1⟩
  · change 0 < cap (x 2) (x 1) (x 3) ∧ 0 < cap (x 0) (x 2) (x 5) ∧ 0 < cap (x 0) (x 1) (x 4)
    exact ⟨by rw [cap_symm]; exact h.1,h.2.2,h.2.1⟩

private def smallest (x : Vec) : ℝ := min (x 0) (min (x 1) (x 2))

private theorem swap_smallest (s : Fin 2) (x : Vec) : smallest (x ∘ swap s) = smallest x := by
  fin_cases s
  · change min (x 1) (min (x 0) (x 2)) = min (x 0) (min (x 1) (x 2))
    exact min_left_comm _ _ _
  · change min (x 0) (min (x 2) (x 1)) = min (x 0) (min (x 1) (x 2))
    rw [min_comm (x 2) (x 1)]

private def Goal (x : Vec) : Prop := ∀ k, smallest x ≤ value x (wTable k)

private theorem transfer (s : Fin 2) (x : Vec) (h : Goal (x ∘ swap s)) : Goal x := by
  simpa only [Goal,swap_w,swap_smallest] using h

private theorem distinct01 (x : Vec) (h : Generic x) : x 0 ≠ x 1 := (h 0 1 (by decide)).2.1
private theorem distinct12 (x : Vec) (h : Generic x) : x 1 ≠ x 2 := (h 1 2 (by decide)).2.1

/-- A checked lower bound on each of the five charts. -/
def ChartLower : Prop := ∀ (c k : Fin 5) (x z : Vec), (∀ j, 0 ≤ z j) →
  LaurentSection.Represents (SixRow96Packed.chart c) x z → x 2 ≤ value x (wTable k)

private theorem generic_lower (hCheck : ChartLower) (x : Vec)
    (hx : ∀ i, 0 < x i) (hg : Generic x) (hc : Capped x) : Goal x := by
  have sorted (v : Vec) (hv : ∀ i, 0 < v i) (hg : Generic v) (hc : Capped v)
      (ho : v 2 < v 1 ∧ v 1 < v 0) : Goal v := by
    obtain ⟨c,z,hz,hr⟩ := SixRow96ChartGeometry.cover v hv ho hg hc
    have h (k : Fin 5) := hCheck c k v z hz hr
    have hs : smallest v ≤ v 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact fun k => hs.trans (h k)
  have below (v : Vec) (hv : ∀ i, 0 < v i) (hg : Generic v) (hc : Capped v)
      (h₁ : v 2 < v 1) (h₀ : v 2 < v 0) : Goal v := by
    rcases lt_or_gt_of_ne (distinct01 v hg) with h | h
    · apply transfer 0 v
      exact sorted (v ∘ swap 0) (fun i => hv _) (swap_generic 0 v hg) (swap_caps 0 v hc) ⟨h₀,h⟩
    · exact sorted v hv hg hc ⟨h₁,h⟩
  have first_two (v : Vec) (hv : ∀ i, 0 < v i) (hg : Generic v) (hc : Capped v) (h₀ : v 1 < v 0) : Goal v := by
    rcases lt_or_gt_of_ne (distinct12 v hg) with h | h
    · apply transfer 1 v
      exact below (v ∘ swap 1) (fun i => hv _) (swap_generic 1 v hg) (swap_caps 1 v hc) h h₀
    · exact sorted v hv hg hc ⟨h,h₀⟩
  rcases lt_or_gt_of_ne (distinct01 x hg) with h | h
  · apply transfer 0 x
    exact first_two (x ∘ swap 0) (fun i => hx _) (swap_generic 0 x hg) (swap_caps 0 x hc) h
  · exact first_two x hx hg hc h

private def perturb (x : Vec) (t : ℝ) (i : Fin 6) : ℝ :=
  if i.val < 3 then x i+((i.val:ℝ)+1)*t else x i

private theorem perturb_zero (x : Vec) : perturb x 0 = x := by funext i; simp [perturb]

private theorem perturb_single (x : Vec) (t : ℝ) (i : Fin 3) :
    perturb x t (Fin.castAdd 3 i) = x (Fin.castAdd 3 i)+((i.val:ℝ)+1)*t := by simp [perturb,i.isLt]

private theorem perturb_cont (x : Vec) : Continuous (perturb x) := by
  apply continuous_pi
  intro i
  unfold perturb
  split <;> fun_prop

private theorem eventually_avoid {g : ℝ → ℝ} (hg : Continuous g) (u : ℝ)
    (hf : g 0 = u → ∀ t > 0, g t ≠ u) : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≠ u := by
  by_cases h : g 0 = u
  · apply Filter.Eventually.mono self_mem_nhdsWithin
    exact fun t ht => hf h t ht
  · have hOpen : IsOpen {x | g x ≠ u} := isOpen_ne.preimage hg
    have hn : ∀ᶠ t in 𝓝 (0:ℝ), g t ≠ u := hOpen.mem_nhds h
    exact hn.filter_mono nhdsWithin_le_nhds

private theorem generic_perturb (x : Vec) (hx : ∀ i, 0 < x i) : ∀ᶠ t in 𝓝[>] (0 : ℝ), Generic (perturb x t) := by
  simp only [Generic,Filter.eventually_all]
  intro i j hij
  have hc (i : Fin 3) : Continuous (fun t => perturb x t (Fin.castAdd 3 i)) :=
    (continuous_apply (Fin.castAdd 3 i)).comp (perturb_cont x)
  have h₁ := eventually_avoid (hc i) 1 (fun he t ht => by
    rw [perturb_zero] at he
    rw [perturb_single,he]
    have hs : 0 < ((i.val:ℝ)+1)*t := by positivity
    linarith only [hs])
  have h₂ := eventually_avoid ((hc i).sub (hc j)) 0 (fun he t ht => by
    change perturb x 0 (Fin.castAdd 3 i)-perturb x 0 (Fin.castAdd 3 j) = 0 at he
    rw [perturb_zero] at he
    change perturb x t (Fin.castAdd 3 i)-perturb x t (Fin.castAdd 3 j) ≠ 0
    simp only [perturb_single]
    have hin : (i.val:ℝ) ≠ (j.val:ℝ) := by exact_mod_cast (Fin.val_ne_of_ne hij)
    intro hz
    have hd : ((i.val:ℝ)-(j.val:ℝ))*t = 0 := by linear_combination hz-he
    exact (mul_ne_zero (sub_ne_zero.mpr hin) ht.ne') hd)
  have h₃ := eventually_avoid ((hc i).mul (hc j)) 1 (fun he t ht => by
    change perturb x 0 (Fin.castAdd 3 i)*perturb x 0 (Fin.castAdd 3 j) = 1 at he
    rw [perturb_zero] at he
    change perturb x t (Fin.castAdd 3 i)*perturb x t (Fin.castAdd 3 j) ≠ 1
    simp only [perturb_single]
    have hp (l : Fin 3) : x (Fin.castAdd 3 l) < x (Fin.castAdd 3 l)+((l.val:ℝ)+1)*t := by
      have hp : 0 < ((l.val:ℝ)+1)*t := by positivity
      linarith only [hp]
    have hMul := (mul_lt_mul_of_pos_right (hp i) (hx (Fin.castAdd 3 j))).trans
      (mul_lt_mul_of_pos_left (hp j) ((hx (Fin.castAdd 3 i)).trans (hp i)))
    rw [he] at hMul
    exact hMul.ne')
  filter_upwards [h₁,h₂,h₃] with t h₁ h₂ h₃
  exact ⟨h₁,sub_ne_zero.mp h₂,h₃⟩

/-- The closed lower estimate extends across all sorting and cap boundaries. -/
theorem extrapolator_pos (hCheck : ChartLower) (x : Vec)
    (hx : ∀ i, 0 < x i) (hc : Capped x) (k : Fin 5) : 0 < value x (wTable k) := by
  let f := perturb x
  have hCont := perturb_cont x
  have hG := generic_perturb x hx
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 0 < f t i := by
    rw [Filter.eventually_all]
    intro i
    have hi : Continuous (fun t => f t i) := (continuous_apply i).comp hCont
    have hn : ∀ᶠ t in 𝓝 (0:ℝ), 0 < f t i := (isOpen_lt continuous_const hi).mem_nhds
      (by simpa only [Set.mem_ofPred_eq,f,perturb_zero] using hx i)
    exact hn.filter_mono nhdsWithin_le_nhds
  have hCap (i j l : Fin 6) (hc₀ : 0 < cap (x i) (x j) (x l)) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < cap (f t i) (f t j) (f t l) := by
    have h' (r : Fin 6) : Continuous (fun t => f t r) := (continuous_apply r).comp hCont
    have he : Continuous (fun t => cap (f t i) (f t j) (f t l)) := by unfold cap; fun_prop
    have hn : ∀ᶠ t in 𝓝 (0:ℝ), 0 < cap (f t i) (f t j) (f t l) := (isOpen_lt continuous_const he).mem_nhds
      (by simpa only [Set.mem_ofPred_eq,f,perturb_zero] using hc₀)
    exact hn.filter_mono nhdsWithin_le_nhds
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), smallest (f t) ≤ value (f t) (wTable k) := by
    filter_upwards [hG,hp,hCap 1 2 3 hc.1,hCap 0 1 4 hc.2.1,hCap 0 2 5 hc.2.2] with t hg hp hd he hf
    exact generic_lower hCheck (f t) hp hg ⟨hd,he,hf⟩ k
  have hs (i : Fin 6) : Continuous (fun t => f t i) := (continuous_apply i).comp hCont
  have hL : Continuous (fun t => smallest (f t)) := (hs 0).min ((hs 1).min (hs 2))
  have hR : Continuous (fun t => value (f t) (wTable k)) := MixedSingletonPolynomial.continuous_value f hCont _
  have he := le_of_tendsto_of_tendsto (hL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h
  have hp0 : 0 < smallest x := lt_min (hx 0) (lt_min (hx 1) (hx 2))
  exact hp0.trans_le (by simpa only [f,perturb_zero] using he)

end OMA.MDO4.SixRow96Scalar
