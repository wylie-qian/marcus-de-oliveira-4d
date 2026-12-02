import MDO4.HarmonicPrincipalBudget

/-! Parameterize the two harmonic inequalities that share a singleton coefficient in row 5. -/
namespace OMA.MDO4.SharedReciprocal

inductive Branch
  | low | middle | high
  deriving DecidableEq

def Represents (branch : Branch) (k l p d e : ℝ) (z : Fin 3 → ℝ) : Prop :=
  let r := z 0
  let s := z 1
  let t := z 2
  match branch with
  | .low => p = k+r ∧ e=s ∧ d=t
  | .middle => 0 < k-l ∧ p*(1+r) = l+k*r ∧ e*((k-l)*(1+s)) = (1+r)*s ∧ d=t
  | .high => 0 < r ∧ 0 < k-l+k*r ∧ p*(1+r) = l ∧
      e*((k-l+k*r)*(1+s)) = (1+r)*s ∧ d*(l*r*(1+t)) = (1+r)*t

theorem cap_of_harmonic {a b c y e : ℝ} (ha : 0 < a) (hy : 0 < y) (he : 0 < e)
    (h : a*(b+c+y*e/(y+e)) < 1) :
    0 < 1-a*(b+c) ∧ a/(1-a*(b+c)) < 1/y+1/e := by
  have hs : 0 < y+e := add_pos hy he
  have ht := mul_pos ha (div_pos (mul_pos hy he) hs)
  have hu : 0 < 1-a*(b+c) := by nlinarith only [ht,h]
  refine ⟨hu,(div_lt_iff₀ hu).2 ?_⟩
  have hv : a*y*e < (1-a*(b+c))*(y+e) := by
    have heq : (y*e/(y+e))*(y+e)=y*e := div_mul_cancel₀ _ hs.ne'
    nlinarith only [mul_lt_mul_of_pos_right h hs,congrArg (a*·) heq]
  apply (mul_lt_mul_iff_of_pos_right (mul_pos hy he)).1
  field_simp [hy.ne',he.ne'] at *
  nlinarith only [hv]

theorem threshold_order {a b c : ℝ} (hac : c ≤ a) (hp : a*c < 1)
    (ha : 0 < 1-a*(b+c)) (hc : 0 < 1-c*(a+b)) :
    c/(1-c*(a+b)) ≤ a/(1-a*(b+c)) := by
  apply (div_le_div_iff₀ hc ha).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr hp.le)]

private theorem compact (w : ℝ) (hw : 0 < w) (hb : w < 1) :
    ∃ s : ℝ, 0 < s ∧ w*(1+s)=s := by
  have h := sub_pos.mpr hb
  refine ⟨w/(1-w),div_pos hw h,?_⟩
  field_simp [h.ne']
  ring

private theorem compact_at {v q p : ℝ} (hv : 0 < v) (h : p < q) (hcap : q < p+1/v) :
    ∃ s : ℝ, 0 < s ∧ (v*(q-p))*(1+s)=s := by
  apply compact _ (mul_pos hv (sub_pos.mpr h))
  have hh : q-p < 1/v := by linarith only [hcap]
  simpa only [mul_comm v (q-p)] using (lt_div_iff₀ hv).1 hh

/-- Endpoints of the middle interval allow a zero parameter. The final range has positive r. -/
theorem cover {k l p d e : ℝ} (hp : 0 < p) (hd : 0 < d) (he : 0 < e)
    (hE : k < p+1/e) (hD : l < p+1/d) :
    ∃ branch z, (∀ i, 0 ≤ z i) ∧ Represents branch k l p d e z := by
  by_cases low : k ≤ p
  · refine ⟨.low,![p-k,e,d],?_,?_,rfl,rfl⟩
    · intro i
      fin_cases i <;> first | exact (sub_nonneg.mpr low) | exact he.le | exact hd.le
    · change p=k+(p-k)
      ring
  have hk : p < k := lt_of_not_ge low
  obtain ⟨s,hs,hseq⟩ := compact_at he hk hE
  by_cases mid : l ≤ p
  · let r := (p-l)/(k-p)
    have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr mid) (sub_pos.mpr hk).le
    have hrk : r*(k-p)=p-l := div_mul_cancel₀ _ (sub_pos.mpr hk).ne'
    have heq : (k-p)*(1+r)=k-l := by nlinarith only [hrk]
    refine ⟨.middle,![r,s,d],?_,sub_pos.mpr (mid.trans_lt hk),?_,?_,rfl⟩
    · intro i
      fin_cases i <;> first | exact hr | exact hs.le | exact hd.le
    · change p*(1+r)=l+k*r
      nlinarith only [hrk]
    · change e*((k-l)*(1+s))=(1+r)*s
      rw [← heq]
      nlinarith only [congrArg ((1+r)*·) hseq]
  have hl : p < l := lt_of_not_ge mid
  obtain ⟨t,ht,hteq⟩ := compact_at hd hl hD
  let r := (l-p)/p
  have hr : 0 < r := div_pos (sub_pos.mpr hl) hp
  have hrp : r*p=l-p := div_mul_cancel₀ _ hp.ne'
  have heq : (k-p)*(1+r)=k-l+k*r := by nlinarith only [hrp]
  have heq' : (l-p)*(1+r)=l*r := by nlinarith only [hrp]
  have hk' : 0 < k-l+k*r := heq ▸ mul_pos (sub_pos.mpr hk) (add_pos zero_lt_one hr)
  refine ⟨.high,![r,s,t],?_,hr,hk',?_,?_,?_⟩
  · intro i
    fin_cases i <;> first | exact hr.le | exact hs.le | exact ht.le
  · change p*(1+r)=l
    nlinarith only [hrp]
  · change e*((k-l+k*r)*(1+s))=(1+r)*s
    rw [← heq]
    nlinarith only [congrArg ((1+r)*·) hseq]
  · change d*(l*r*(1+t))=(1+r)*t
    rw [← heq']
    nlinarith only [congrArg ((1+r)*·) hteq]

end OMA.MDO4.SharedReciprocal
