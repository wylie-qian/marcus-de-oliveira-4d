import MDO4.PrincipalCharts
import Mathlib.Analysis.Convex.PathConnected

/-! The positive principal square roots satisfying the triangle and projected budget conditions are path connected. -/

namespace OMA.MDO4.PrincipalTriangleDomain

open Set
open scoped BigOperators

abbrev Triple := Fin 3 → ℝ

/-- The three ordinary coefficients admit normalized principal masses with strict budget. -/
def Feasible (a : Triple) : Prop :=
  ∃ m : Triple, (∀ i, 0 < m i) ∧ (∀ i j, i ≠ j → 1 ≤ m i*m j) ∧ ∑ i, a i*m i < 2

theorem Feasible.mono {a b : Triple} (h : a ≤ b) (hb : Feasible b) : Feasible a := by
  obtain ⟨m,hm,hpairs,hcost⟩ := hb
  refine ⟨m,hm,hpairs,?_⟩
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (hm i).le).trans_lt hcost

theorem sum_complement (x : Triple) (i : Fin 3) :
    (∑ j ∈ Finset.univ.erase i, x j) + x i = x 0+x 1+x 2 := by
  rw [Finset.sum_erase_add _ _ (Finset.mem_univ i),Fin.sum_univ_three]

theorem Feasible.star {x : Triple} (h : Feasible x) (hx : ∀ i, 0 ≤ x i) (i : Fin 3) :
    x i*(∑ j ∈ Finset.univ.erase i, x j) < 1 := by
  obtain ⟨m,hm,hpairs,hcost⟩ := h
  rw [Fin.sum_univ_three] at hcost
  have h01 : (1:ℝ)^2 ≤ m 0*m 1 := by simpa using hpairs 0 1 (by decide)
  have h02 : (1:ℝ)^2 ≤ m 0*m 2 := by simpa using hpairs 0 2 (by decide)
  have h10 : (1:ℝ)^2 ≤ m 1*m 0 := by simpa using hpairs 1 0 (by decide)
  have h12 : (1:ℝ)^2 ≤ m 1*m 2 := by simpa using hpairs 1 2 (by decide)
  have h20 : (1:ℝ)^2 ≤ m 2*m 0 := by simpa using hpairs 2 0 (by decide)
  have h21 : (1:ℝ)^2 ≤ m 2*m 1 := by simpa using hpairs 2 1 (by decide)
  fin_cases i
  · have he : (∑ j ∈ Finset.univ.erase (0 : Fin 3), x j) = x 1+x 2 := by
      linarith only [sum_complement x 0]
    change x 0 * (∑ j ∈ Finset.univ.erase (0 : Fin 3), x j) < 1
    rw [he]
    exact SpectralOrbit.principal_star_budget zero_lt_one (hm 0).le (hx 0) (hx 1) (hx 2) h01 h02 (by linarith only [hcost])
  · have he : (∑ j ∈ Finset.univ.erase (1 : Fin 3), x j) = x 0+x 2 := by
      linarith only [sum_complement x 1]
    change x 1 * (∑ j ∈ Finset.univ.erase (1 : Fin 3), x j) < 1
    rw [he]
    exact SpectralOrbit.principal_star_budget zero_lt_one (hm 1).le (hx 1) (hx 0) (hx 2) h10 h12 (by linarith only [hcost])
  · have he : (∑ j ∈ Finset.univ.erase (2 : Fin 3), x j) = x 0+x 1 := by
      linarith only [sum_complement x 2]
    change x 2 * (∑ j ∈ Finset.univ.erase (2 : Fin 3), x j) < 1
    rw [he]
    exact SpectralOrbit.principal_star_budget zero_lt_one (hm 2).le (hx 2) (hx 0) (hx 1) h20 h21 (by linarith only [hcost])

private theorem Feasible.small_sum {x : Triple} (h : Feasible x) (hx : ∀ i, 0 ≤ x i) (hp : ∀ i, x i < 1) :
    ∑ i, x i < 2 := by
  obtain ⟨m,hm,hpair,hcost⟩ := h
  rw [Fin.sum_univ_three] at hcost ⊢
  have hr := (SpectralOrbit.principal_budget_region (x 0) (x 1) (x 2) (hx 0) (hx 1) (hx 2)).mp
    ⟨m 0,m 1,m 2,hm 0,hm 1,hm 2,hpair 0 1 (by decide),hpair 0 2 (by decide),hpair 1 2 (by decide),hcost⟩
  rcases hr with h | h | h | h
  · exact h.2.2.2
  · exact ((not_le_of_gt (hp 0)) h.1).elim
  · exact ((not_le_of_gt (hp 1)) h.1).elim
  · exact ((not_le_of_gt (hp 2)) h.1).elim

theorem Feasible.covers {x : Triple} (h : Feasible x) (hx : ∀ i, 0 ≤ x i) :
    ∃ c y, (∀ i, 0 ≤ y i) ∧ ProjectiveSection.Represents (PrincipalCharts.three c) x y :=
  PrincipalCharts.covers_three x hx (h.star hx) (h.small_sum hx)

open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open CanonicalMatrixBudget (canonicalObstruction unitary_principal_product)

theorem feasible_of_unitary (U : SpectralOrbit.Unitary4) (x : Triple) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (PrincipalCharts.firstThree i)) <
      -expectation (weight U) exceptional) : Feasible x := by
  let m (i : Fin 3) := ordinaryCost (weight U) (PrincipalCharts.firstThree i)
  let τ := canonicalObstruction (weight U)
  have hm (i : Fin 3) : 0 ≤ m i := ordinaryCost_nonneg U _
  have hsum : (∑ i, x i*m i) < 2*τ := by
    dsimp only [m,τ,canonicalObstruction]
    linarith only [hc]
  have hτ : 0 < τ := by
    linarith only [hsum,Finset.sum_nonneg (s := Finset.univ) (f := fun i => x i*m i)
      (fun i _ => mul_nonneg (hx i) (hm i))]
  have hEq (i : Fin 3) : m i = SpectralOrbit.principal (weight U) i.succ := by
    fin_cases i <;> rfl
  have hp (i j : Fin 3) (hij : i ≠ j) : τ^2 ≤ m i*m j := by
    rw [hEq i,hEq j]
    exact unitary_principal_product U i.succ j.succ i.succ_ne_zero j.succ_ne_zero
      (fun he => hij (Fin.succ_injective _ he)) hτ.le
  have hmp (i : Fin 3) : 0 < m i := by
    obtain ⟨j,hj⟩ : ∃ j : Fin 3, i ≠ j := by revert i; decide +kernel
    have hh := (sq_pos_of_pos hτ).trans_le (hp i j hj)
    exact pos_of_mul_pos_left hh (hm j)
  refine ⟨fun i => m i/τ,fun i => div_pos (hmp i) hτ,fun i j hij => ?_,?_⟩
  · rw [div_mul_div_comm,← pow_two,le_div_iff₀ (sq_pos_of_pos hτ),one_mul]
    exact hp i j hij
  · simp_rw [← mul_div_assoc,← Finset.sum_div]
    exact (div_lt_iff₀ hτ).mpr hsum

/-- All three positive coordinates are the side lengths of a nondegenerate triangle. -/
def Triangle (u : Triple) : Prop := ∀ i, 0 < u i ∧ u i < ∑ j ∈ Finset.univ.erase i, u j

def discriminant (a b c : ℝ) : ℝ := a^4+b^4+c^4-2*(a^2*b^2+a^2*c^2+b^2*c^2)

private theorem discriminant_eq (a b c : ℝ) :
    discriminant a b c = -(a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c) := by
  unfold discriminant
  ring

private theorem first_side_of_discriminant {a b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hd : discriminant a b c < 0) : a < b+c := by
  by_contra! hn
  rw [discriminant_eq] at hd
  have h₀ : -(a+b+c) ≤ 0 := by linarith only [hn,hb,hc]
  have h₁ : -a+b+c ≤ 0 := by linarith only [hn]
  have h₂ : 0 ≤ a-b+c := by linarith only [hn,hc]
  have h₃ : 0 ≤ a+b-c := by linarith only [hn,hb]
  exact (mul_nonneg (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h₀ h₁) h₂) h₃).not_gt hd

theorem triangle_iff (u : Triple) (hu : ∀ i, 0 < u i) :
    Triangle u ↔ discriminant (u 0) (u 1) (u 2) < 0 := by
  have h₀ : (∑ j ∈ Finset.univ.erase (0 : Fin 3), u j) = u 1+u 2 := by
    linarith only [sum_complement u 0]
  have h₁ : (∑ j ∈ Finset.univ.erase (1 : Fin 3), u j) = u 0+u 2 := by
    linarith only [sum_complement u 1]
  have h₂ : (∑ j ∈ Finset.univ.erase (2 : Fin 3), u j) = u 0+u 1 := by
    linarith only [sum_complement u 2]
  constructor
  · intro h
    have t₀ := (h 0).2.trans_eq h₀
    have t₁ := (h 1).2.trans_eq h₁
    have t₂ := (h 2).2.trans_eq h₂
    rw [discriminant_eq]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by linarith only [hu 0,hu 1,hu 2]) (by linarith only [t₀]))
      (by linarith only [t₁])) (by linarith only [t₂])
  · intro h i
    refine ⟨hu i,?_⟩
    have ha := first_side_of_discriminant (hu 1) (hu 2) h
    have hb : u 1 < u 0+u 2 := by
      apply first_side_of_discriminant (hu 0) (hu 2)
      have he : discriminant (u 1) (u 0) (u 2) = discriminant (u 0) (u 1) (u 2) := by
        unfold discriminant
        ring
      rwa [he]
    have hc : u 2 < u 0+u 1 := by
      apply first_side_of_discriminant (hu 0) (hu 1)
      have he : discriminant (u 2) (u 0) (u 1) = discriminant (u 0) (u 1) (u 2) := by
        unfold discriminant
        ring
      rwa [he]
    fin_cases i
    · change u 0 < ∑ j ∈ Finset.univ.erase (0 : Fin 3), u j
      rwa [h₀]
    · change u 1 < ∑ j ∈ Finset.univ.erase (1 : Fin 3), u j
      rwa [h₁]
    · change u 2 < ∑ j ∈ Finset.univ.erase (2 : Fin 3), u j
      rwa [h₂]

/-- Square-root coordinates for the admissible principal triples. -/
def domain : Set Triple := {u | Triangle u ∧ Feasible (fun i => (u i)^2)}

private def small : Set Triple := {u | Triangle u ∧ ∀ i, u i < 1/2}

private theorem small_mem_domain {u : Triple} (hu : u ∈ small) : u ∈ domain := by
  refine ⟨hu.1,fun _ => 1,fun _ => zero_lt_one,fun i j _ => by norm_num,?_⟩
  change (∑ i, (u i)^2 * 1) < 2
  simp only [mul_one,Fin.sum_univ_three]
  have hs (i : Fin 3) : (u i)^2 < (1/2 : ℝ)^2 :=
    (sq_lt_sq₀ (hu.1 i).1.le (by norm_num)).mpr (hu.2 i)
  linarith only [hs 0,hs 1,hs 2]

private theorem small_convex : Convex ℝ small := by
  apply convex_iff_forall_pos.mpr
  intro u hu v hv a b ha hb hab
  refine ⟨fun i => ?_,fun i => ?_⟩
  · change 0 < a*u i+b*v i ∧ a*u i+b*v i < ∑ j ∈ Finset.univ.erase i, (a*u j+b*v j)
    refine ⟨add_pos (mul_pos ha (hu.1 i).1) (mul_pos hb (hv.1 i).1),?_⟩
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    exact add_lt_add (mul_lt_mul_of_pos_left (hu.1 i).2 ha) (mul_lt_mul_of_pos_left (hv.1 i).2 hb)
  · change a*u i+b*v i < 1/2
    linarith only [mul_lt_mul_of_pos_left (hu.2 i) ha,mul_lt_mul_of_pos_left (hv.2 i) hb,hab]

private theorem small_nonempty : small.Nonempty := by
  refine ⟨fun _ => (1/4 : ℝ),fun i => ?_,fun i => by norm_num⟩
  have hCard : (Finset.univ.erase i).card = 2 := by simp [Finset.card_erase_of_mem, Fintype.card_fin]
  norm_num [hCard]

private theorem scale_mem {u : Triple} (hu : u ∈ domain) {t : ℝ} (h₀ : 0 < t) (h₁ : t ≤ 1) :
    t • u ∈ domain := by
  refine ⟨fun i => ?_,hu.2.mono ?_⟩
  · change 0 < t*u i ∧ t*u i < ∑ j ∈ Finset.univ.erase i, t*u j
    refine ⟨mul_pos h₀ (hu.1 i).1,?_⟩
    rw [← Finset.mul_sum]
    exact mul_lt_mul_of_pos_left (hu.1 i).2 h₀
  · intro i
    change (t*u i)^2 ≤ (u i)^2
    have hi := (hu.1 i).1.le
    exact pow_le_pow_left₀ (mul_nonneg h₀.le hi) (by simpa using mul_le_mul_of_nonneg_right h₁ hi) _

private theorem joins_small (u : Triple) (hu : u ∈ domain) : ∃ v ∈ small, JoinedIn domain u v := by
  let d := 2*(1+∑ i, u i)
  let t := 1/d
  have hsum : 0 ≤ ∑ i, u i := Finset.sum_nonneg (fun i _ => (hu.1 i).1.le)
  have hd : 0 < d := by dsimp [d]; linarith only [hsum]
  have h₀ : 0 < t := div_pos zero_lt_one hd
  have h₁ : t ≤ 1 := by
    dsimp only [t]
    apply (div_le_iff₀ hd).mpr
    dsimp only [d]
    linarith only [hsum]
  have hmem : t • u ∈ domain := scale_mem hu h₀ h₁
  refine ⟨t • u,⟨hmem.1,?_⟩,?_⟩
  · intro i
    have hi := Finset.single_le_sum (s := Finset.univ) (f := u) (fun j _ => (hu.1 j).1.le) (Finset.mem_univ i)
    change (1/d)*u i < 1/2
    rw [div_mul_eq_mul_div,one_mul]
    apply (div_lt_iff₀ hd).mpr
    dsimp only [d]
    linarith only [hi]
  · have hinterval := (convex_Icc t (1 : ℝ)).isPathConnected
      (⟨1, h₁, le_rfl⟩ : (Icc t 1).Nonempty)
    have hj := hinterval.joinedIn 1 (mem_Icc.mpr ⟨h₁,le_rfl⟩) t (mem_Icc.mpr ⟨le_rfl,h₁⟩)
    have hmapped := hj.map (f := fun x : ℝ => x • u) (continuous_id.smul continuous_const)
    have hsub : (fun x : ℝ => x • u) '' Icc t 1 ⊆ domain := by
      rintro _ ⟨w,hw,rfl⟩
      exact scale_mem hu (h₀.trans_le hw.1) hw.2
    simpa only [one_smul] using hmapped.mono hsub

/-- Shrink two admissible square-root triples into the convex small triangle region. -/
theorem pathConnected : IsPathConnected domain := by
  apply isPathConnected_iff.mpr
  obtain ⟨v,hv⟩ := small_nonempty
  refine ⟨⟨v,small_mem_domain hv⟩,fun x hx y hy => ?_⟩
  obtain ⟨x',hx',hX⟩ := joins_small x hx
  obtain ⟨y',hy',hY⟩ := joins_small y hy
  have h := (small_convex.isPathConnected small_nonempty).joinedIn x' hx' y' hy'
  exact (hX.trans (h.mono (fun _ hw => small_mem_domain hw))).trans hY.symm

end OMA.MDO4.PrincipalTriangleDomain
