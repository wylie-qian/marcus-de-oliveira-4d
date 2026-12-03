import MDO4.SixRow96ChartGeometry

/-! Four affine parameter regions for the genuine CCF inequalities on row 96. -/
namespace OMA.MDO4.Paired96Simplex

open Matrix
open scoped BigOperators Matrix
open SixRow96ChartGeometry (Vec Capped cap)

/-- The singleton vertices in each region, multiplied by two. -/
def vertices : Fin 4 → Fin 4 → Fin 3 → ℕ :=
  ![![![0,0,0],![2,0,0],![1,1,0],![1,1,1]],
    ![![2,0,0],![2,2,0],![1,1,0],![1,1,1]],
    ![![2,0,0],![2,2,0],![2,1,1],![1,1,1]],
    ![![2,2,0],![2,2,2],![2,1,1],![1,1,1]]]

def total (w : Fin 4 → ℝ) : ℝ := 2 * ∑ i, w i
def coordinate (j : Fin 4) (w : Fin 4 → ℝ) (i : Fin 3) : ℝ := ∑ k, w k * vertices j k i
def first : Fin 3 → Fin 3 := ![1,0,0]
def second : Fin 3 → Fin 3 := ![2,1,2]
def threshold : Fin 3 → Fin 4 := ![3,1,2]

def capNumerator (j : Fin 4) (w : Fin 4 → ℝ) (i : Fin 3) : ℝ :=
  coordinate j w (first i) + coordinate j w (second i)

def numerator (j : Fin 4) (w : Fin 4 → ℝ) (t : Fin 3 → ℝ) (i : Fin 6) : ℝ :=
  Fin.addCases (coordinate j w) (fun k => if threshold k ≤ j then total w * t k else t k) i

def denominator (j : Fin 4) (w : Fin 4 → ℝ) (t : Fin 3 → ℝ) (i : Fin 6) : ℝ :=
  Fin.addCases (fun k => total w-coordinate j w k)
    (fun k => if threshold k ≤ j then capNumerator j w k+(capNumerator j w k-total w)*t k else 1) i

private theorem vertices_le (j : Fin 4) (i : Fin 4) (k : Fin 3) : vertices j i k ≤ 2 := by
  revert j i k
  decide +kernel

private theorem vertex_cap (j : Fin 4) (i : Fin 4) (k : Fin 3) (h : threshold k ≤ j) :
    2 ≤ vertices j i (first k)+vertices j i (second k) := by
  revert j i k
  decide +kernel

theorem total_le_cap (j : Fin 4) (w : Fin 4 → ℝ) (k : Fin 3) (hw : ∀ i, 0 ≤ w i)
    (h : threshold k ≤ j) : total w ≤ capNumerator j w k := by
  unfold capNumerator coordinate total
  rw [mul_comm,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast vertex_cap j l k h) (hw l)

theorem denominator_nonneg (j : Fin 4) (w : Fin 4 → ℝ) (t : Fin 3 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i) (i : Fin 6) : 0 ≤ denominator j w t i := by
  refine Fin.addCases (m := 3) (n := 3) ?_ ?_ i
  · intro k
    simp only [denominator,Fin.addCases_left]
    change 0 ≤ 2*(∑ i, w i)-∑ i, w i*vertices j i k
    rw [mul_comm,Finset.sum_mul]
    exact sub_nonneg.mpr (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by exact_mod_cast vertices_le j i k) (hw i))
  · intro k
    simp only [denominator,Fin.addCases_right]
    split
    · rename_i h
      have hs := total_le_cap j w k hw h
      have hp : 0 ≤ total w := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hw i)
      exact add_nonneg (hp.trans hs) (mul_nonneg (sub_nonneg.mpr hs) (ht k))
    · exact zero_le_one

private theorem affine_cover (A B C : ℝ) (hAB : B ≤ A) (hBC : C ≤ B) (hC : 0 ≤ C) (hA : A ≤ 1) :
    ∃ j : Fin 4, ∃ w : Fin 4 → ℝ, (∀ i, 0 ≤ w i) ∧ total w = 2 ∧
      ∀ i, coordinate j w i = 2*(![A,B,C] : Fin 3 → ℝ) i := by
  by_cases h₁ : A+B ≤ 1
  · refine ⟨0, ![1-A-B,A-B,2*(B-C),2*C], ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact (by linarith only [h₁] : 0 ≤ 1-A-B)
      · exact sub_nonneg.mpr hAB
      · exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr hBC)
      · exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC
    · simp [total,Fin.sum_univ_four]; ring
    · intro i; fin_cases i <;> simp [coordinate,vertices,Fin.sum_univ_four] <;> ring
  · by_cases h₂ : A+C ≤ 1
    · refine ⟨1, ![A-B,A+B-1,2*(1-A-C),2*C], ?_, ?_, ?_⟩
      · intro i
        fin_cases i
        · exact sub_nonneg.mpr hAB
        · exact sub_nonneg.mpr (le_of_lt (lt_of_not_ge h₁))
        · exact (by linarith only [h₂] : 0 ≤ 2*(1-A-C))
        · exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC
      · simp [total,Fin.sum_univ_four]; ring
      · intro i; fin_cases i <;> simp [coordinate,vertices,Fin.sum_univ_four] <;> ring
    · by_cases h₃ : B+C ≤ 1
      · refine ⟨2, ![1-B-C,B-C,2*(A+C-1),2*(1-A)], ?_, ?_, ?_⟩
        · intro i
          fin_cases i
          · exact (by linarith only [h₃] : 0 ≤ 1-B-C)
          · exact sub_nonneg.mpr hBC
          · exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h₂)))
          · exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr hA)
        · simp [total,Fin.sum_univ_four]; ring
        · intro i; fin_cases i <;> simp [coordinate,vertices,Fin.sum_univ_four] <;> ring
      · refine ⟨3, ![B-C,B+C-1,2*(A-B),2*(1-A)], ?_, ?_, ?_⟩
        · intro i
          fin_cases i
          · exact sub_nonneg.mpr hBC
          · exact sub_nonneg.mpr (le_of_lt (lt_of_not_ge h₃))
          · exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr hAB)
          · exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr hA)
        · simp [total,Fin.sum_univ_four]; ring
        · intro i; fin_cases i <;> simp [coordinate,vertices,Fin.sum_univ_four] <;> ring

private noncomputable def normalized (x : ℝ) : ℝ := x/(1+x)

private theorem normalized_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : normalized a ≤ normalized b := by
  unfold normalized
  apply (div_le_div_iff₀ (by positivity : 0 < 1+a) (by linarith : 0 < 1+b)).mpr
  linarith only [hab]

private theorem normalized_lt_one (a : ℝ) (ha : 0 ≤ a) : normalized a < 1 := by
  unfold normalized
  exact (div_lt_one (by positivity)).mpr (by linarith)

private theorem normalized_nonneg (a : ℝ) (ha : 0 ≤ a) : 0 ≤ normalized a :=
  div_nonneg ha (by positivity)

private theorem normalized_cap (a b z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < cap a b z) :
    0 < 1+z*(1-normalized a-normalized b) := by
  have pa : 0 < 1+a := by positivity
  have pb : 0 < 1+b := by positivity
  have he : (1+a)*(1+b)*(1+z*(1-normalized a-normalized b)) = cap a b z := by
    unfold normalized cap
    field_simp [pa.ne',pb.ne']
    ring
  exact pos_of_mul_pos_right (he.symm ▸ h) (mul_nonneg pa.le pb.le)

private theorem cross_lift (s l z : ℝ) (hs : 0 < s) (hl : s ≤ l) (hz : 0 ≤ z)
    (hc : 0 < s + (s-l)*z) : ∃ t, 0 ≤ t ∧ 0 < l+(l-s)*t ∧ z*(l+(l-s)*t)=s*t := by
  let t := l*z/(s+(s-l)*z)
  have hp := hs.trans_le hl
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hp.le hz) hc.le
  have he : t*(s+(s-l)*z) = l*z := div_mul_cancel₀ _ hc.ne'
  refine ⟨t,ht,add_pos_of_pos_of_nonneg hp (mul_nonneg (sub_nonneg.mpr hl) ht),?_⟩
  linear_combination -he

/-- The four charts cover the ordered positive CCF domain, including ties and shared faces. -/
theorem cover (x : Vec) (hx : ∀ i, 0 ≤ x i) (ho : x 2 ≤ x 1 ∧ x 1 ≤ x 0) (hc : Capped x) :
    ∃ j : Fin 4, ∃ w : Fin 4 → ℝ, ∃ t : Fin 3 → ℝ,
      (∀ i, 0 ≤ w i) ∧ total w = 2 ∧ (∀ i, 0 ≤ t i) ∧
      ∀ i, 0 < denominator j w t i ∧ x i*denominator j w t i = numerator j w t i := by
  let y : Fin 3 → ℝ := fun i => normalized (x (Fin.castAdd 3 i))
  obtain ⟨j,w,hw,hS,hcoord⟩ := affine_cover (y 0) (y 1) (y 2)
    (normalized_mono (hx _) ho.2) (normalized_mono (hx _) ho.1) (normalized_nonneg _ (hx _))
    (normalized_lt_one _ (hx _)).le
  have hcoord' (i : Fin 3) : coordinate j w i = 2*y i := by
    rw [hcoord]
    fin_cases i <;> rfl
  have hc' (i : Fin 3) : 0 < 1+x (Fin.natAdd 3 i)*(1-y (first i)-y (second i)) := by
    fin_cases i
    · exact normalized_cap _ _ _ (hx _) (hx _) hc.1
    · exact normalized_cap _ _ _ (hx _) (hx _) hc.2.1
    · exact normalized_cap _ _ _ (hx _) (hx _) hc.2.2
  have hL (i : Fin 3) : capNumerator j w i = 2*(y (first i)+y (second i)) := by
    unfold capNumerator
    rw [hcoord',hcoord']
    ring
  have hval (i : Fin 3) : ∃ t : ℝ, 0 ≤ t ∧
      0 < (if threshold i ≤ j then capNumerator j w i+(capNumerator j w i-total w)*t else 1) ∧
      x (Fin.natAdd 3 i)*(if threshold i ≤ j then capNumerator j w i+(capNumerator j w i-total w)*t else 1) =
        (if threshold i ≤ j then total w*t else t) := by
    by_cases h : threshold i ≤ j
    · simp only [if_pos h]
      have hy : 0 < total w+(total w-capNumerator j w i)*x (Fin.natAdd 3 i) := by
        rw [hS,hL]
        linarith only [hc' i]
      exact cross_lift _ _ _ (by rw [hS]; norm_num) (total_le_cap j w i hw h) (hx _) hy
    · exact ⟨x (Fin.natAdd 3 i),hx _,by simp [h],by simp [h]⟩
  choose t ht hden hnum using hval
  refine ⟨j,w,t,hw,hS,ht,?_⟩
  intro i
  refine Fin.addCases (m := 3) (n := 3) ?_ (fun k => ?_) i
  swap
  · simpa only [denominator,numerator,Fin.addCases_right] using And.intro (hden k) (hnum k)
  intro k
  have hk : 0 < 1+x (Fin.castAdd 3 k) := by have := hx (Fin.castAdd 3 k); positivity
  simp only [denominator,numerator,Fin.addCases_left]
  change 0 < total w-coordinate j w k ∧ x (Fin.castAdd 3 k)*(total w-coordinate j w k) = coordinate j w k
  rw [hS,hcoord']
  refine ⟨by linarith only [normalized_lt_one _ (hx (Fin.castAdd 3 k))], ?_⟩
  dsimp [y,normalized]
  field_simp [hk.ne']
  ring

end OMA.MDO4.Paired96Simplex
