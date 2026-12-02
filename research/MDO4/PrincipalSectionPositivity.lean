import MDO4.CanonicalMatrixBudget
import MDO4.FourSectionData
import MDO4.SectionBudget

/-! Sparse principal-slack certificates on the strict unitary budget. -/

namespace OMA.MDO4.PrincipalSectionPositivity

open scoped BigOperators
open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open CanonicalMatrixBudget (canonicalObstruction unitary_principal_product)
open SectionPolynomial (Term value value_nonneg)

variable {s : ℕ}

private def principalIndex (i : Fin 13) (hi : i.val < 3) : Fin 4 :=
  ⟨i.val + 1, by omega⟩

private theorem principalIndex_ne_zero (i : Fin 13) (hi : i.val < 3) :
    principalIndex i hi ≠ 0 := by
  intro h
  have hval := congrArg Fin.val h
  change i.val + 1 = 0 at hval
  omega

private theorem cost_eq_principal (w : SpectralOrbit.Perm → ℝ) (i : Fin 13) (hi : i.val < 3) :
    ordinaryCost w i = SpectralOrbit.principal w (principalIndex i hi) := by
  fin_cases i <;> first | rfl | (norm_num at hi)

/-- A distinguished principal coordinate times the sum of any other principal
coordinates is strictly below one on the original unitary budget. -/
theorem unitary_slack_pos (U : Unitary4) (axes : Fin s ↪ Fin 13) (star : Fin s)
    (others : Finset (Fin s)) (hstar : (axes star).val < 3)
    (hothers : ∀ i ∈ others, (axes i).val < 3) (hnot : star ∉ others)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i * ordinaryCost (weight U) (axes i)) <
      -expectation (weight U) exceptional) :
    0 < 1 - x star * (∑ i ∈ others, x i) := by
  by_cases hempty : others = ∅
  · simp [hempty]
  let m := ordinaryCost (weight U)
  let τ := canonicalObstruction (weight U)
  let A := m (axes star)
  have hm (i : Fin s) : 0 ≤ m (axes i) := ordinaryCost_nonneg U _
  have hb_all : (∑ i, x i * m (axes i)) < 2 * τ := by
    dsimp only [m, τ, canonicalObstruction]
    linarith only [hcost]
  have hτ : 0 < τ := by
    linarith only [hb_all, Finset.sum_nonneg (s := Finset.univ) (f := fun i => x i * m (axes i))
      (fun i _ => mul_nonneg (hx i) (hm i))]
  have hpair (i : Fin s) (hi : i ∈ others) : τ^2 ≤ A * m (axes i) := by
    have hind : principalIndex (axes star) hstar ≠ principalIndex (axes i) (hothers i hi) := by
      intro he
      have hv := congrArg Fin.val he
      change (axes star).val + 1 = (axes i).val + 1 at hv
      have hsi : star = i := axes.injective (Fin.ext (by omega))
      exact hnot (hsi ▸ hi)
    have hp := unitary_principal_product U _ _ (principalIndex_ne_zero _ _) (principalIndex_ne_zero _ _)
      hind hτ.le
    rwa [← cost_eq_principal (weight U) (axes star) hstar,
      ← cost_eq_principal (weight U) (axes i) (hothers i hi)] at hp
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hA : 0 < A := by
    by_contra! hn
    have he : A = 0 := le_antisymm hn (hm star)
    nlinarith only [show τ^2 ≤ 0 by simpa [he] using hpair i hi, sq_pos_of_pos hτ]
  have hrestrict : (∑ i ∈ insert star others, x i * m (axes i)) ≤ ∑ i, x i * m (axes i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => mul_nonneg (hx i) (hm i))
  have hb : x star * A + (∑ i ∈ others, x i * m (axes i)) < 2*τ := by
    simpa only [Finset.sum_insert hnot, A] using hrestrict.trans_lt hb_all
  have hreserve : (∑ i ∈ others, x i) * τ^2 ≤ (∑ i ∈ others, x i * m (axes i)) * A := by
    simp only [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => by
      nlinarith only [mul_le_mul_of_nonneg_left (hpair i hi) (hx i)]
  have hbudget : x star * A^2 + (∑ i ∈ others, x i) * τ^2 < 2*τ*A := by
    nlinarith only [hreserve, mul_lt_mul_of_pos_right hb hA]
  apply sub_pos.mpr
  rcases (hx star).eq_or_lt with hz | hp
  · simp [← hz]
  · by_contra! hbig
    nlinarith only [mul_lt_mul_of_pos_left hbudget hp, sq_nonneg (x star*A-τ),
      mul_le_mul_of_nonneg_right hbig (sq_nonneg τ)]

private abbrev termValue (x : Fin s → ℝ) (t : Term s) : ℝ :=
  (t.coefficient : ℝ) * (∏ i, x i ^ t.powers i)

private theorem value_append (x : Fin s → ℝ) (l r : List (Term s)) :
    value x (l ++ r) = value x l + value x r := by
  induction l with
  | nil => simp [value]
  | cons t l ih => simp [value, ih, add_assoc]

private theorem value_flatMap {r : ℕ} (x : Fin s → ℝ) (y : Fin r → ℝ)
    (f : Term s → List (Term r)) (l : List (Term s))
    (hf : ∀ t, value y (f t) = termValue x t) :
    value y (l.flatMap f) = value x l := by
  induction l with
  | nil => simp [value]
  | cons t l ih => simp [List.flatMap_cons, value_append, value, hf, ih]

private def bump (j : Fin s) (t : Term s) : Term s :=
  ⟨t.coefficient, fun i => t.powers i + if i = j then 1 else 0⟩

private theorem termValue_bump (x : Fin s → ℝ) (j : Fin s) (t : Term s) :
    termValue x (bump j t) = termValue x t * x j := by
  have h : (∏ i : Fin s, x i ^ (if i = j then 1 else 0)) = x j := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  simp only [termValue, bump, pow_add, Finset.prod_mul_distrib, h, mul_assoc]

/-- The added variable is at index zero. One step multiplies by its sum with
the distinguished variable times the remaining principal-variable sum. -/
private def oneStep (star : Fin s) (others : List (Fin s)) (t : Term (s+1)) :
    List (Term (s+1)) :=
  bump 0 t :: others.map (fun i => bump i.succ (bump star.succ t))

private theorem value_oneStep (u : ℝ) (x : Fin s → ℝ) (star : Fin s) (others : List (Fin s))
    (t : Term (s+1)) :
    value (Fin.cons u x) (oneStep star others t) =
      termValue (Fin.cons u x) t * (u + x star * (others.map x).sum) := by
  have hmap (l : List (Fin s)) :
      value (Fin.cons u x) (l.map (fun i => bump i.succ (bump star.succ t))) =
        termValue (Fin.cons u x) t * x star * (l.map x).sum := by
    induction l with
    | nil => simp [value]
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, value, termValue_bump, Fin.cons_succ, ih]
      ring
  simp only [oneStep, value, termValue_bump, Fin.cons_zero, hmap]
  ring

private def expand (star : Fin s) (others : List (Fin s)) : ℕ → Term (s+1) → List (Term (s+1))
  | 0, t => [t]
  | d+1, t => (oneStep star others t).flatMap (expand star others d)

private theorem value_expand (u : ℝ) (x : Fin s → ℝ) (star : Fin s) (others : List (Fin s))
    (h : u + x star * (others.map x).sum = 1) (d : ℕ) (t : Term (s+1)) :
    value (Fin.cons u x) (expand star others d t) = termValue (Fin.cons u x) t := by
  induction d generalizing t with
  | zero => simp [expand, value]
  | succ d ih =>
    rw [expand, value_flatMap _ _ _ _ ih, value_oneStep, h, mul_one]

private def liftTerm (t : Term s) : Term (s+1) := ⟨t.coefficient, Fin.cons 0 t.powers⟩

private theorem termValue_lift (u : ℝ) (x : Fin s → ℝ) (t : Term s) :
    termValue (Fin.cons u x) (liftTerm t) = termValue x t := by
  simp [termValue, liftTerm, Fin.prod_univ_succ]

private def insertBucket : ℕ → Term s → List (List (Term s)) → List (List (Term s))
  | 0, t, [] => [[t]]
  | 0, t, l :: r => (t :: l) :: r
  | k+1, t, [] => [] :: insertBucket k t []
  | k+1, t, l :: r => l :: insertBucket k t r

private theorem value_insertBucket (x : Fin s → ℝ) (k : ℕ) (t : Term s)
    (groups : List (List (Term s))) :
    value x (insertBucket k t groups).flatten = termValue x t + value x groups.flatten := by
  induction k generalizing groups with
  | zero => cases groups <;> simp [insertBucket, value_append, value]
  | succ k ih =>
    cases groups <;> simp [insertBucket, value_append, value, ih, add_left_comm]

private def buckets (i : Fin s) (l : List (Term s)) : List (List (Term s)) :=
  l.foldr (fun t => insertBucket (t.powers i) t) []

private theorem value_buckets (x : Fin s → ℝ) (i : Fin s) (l : List (Term s)) :
    value x (buckets i l).flatten = value x l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    change value x (insertBucket (t.powers i) t (buckets i l)).flatten =
      termValue x t + value x l
    rw [value_insertBucket, ih]

private def orderByPowers : List (Fin s) → List (Term s) → List (Term s)
  | [], l => l
  | i :: rest, l => (buckets i l).flatMap (orderByPowers rest)

private theorem value_orderByPowers (x : Fin s → ℝ) (indices : List (Fin s)) (l : List (Term s)) :
    value x (orderByPowers indices l) = value x l := by
  induction indices generalizing l with
  | nil => rfl
  | cons i rest ih =>
    rw [orderByPowers, ← value_buckets x i l]
    generalize buckets i l = groups
    induction groups with
    | nil => rfl
    | cons a g hg => simp [List.flatMap_cons, value_append, ih, hg]

private def mergeNext (t : Term s) : List (Term s) → List (Term s)
  | [] => [t]
  | a :: l =>
    if List.ofFn t.powers = List.ofFn a.powers then
      mergeNext ⟨t.coefficient + a.coefficient, a.powers⟩ l
    else t :: mergeNext a l

private theorem value_mergeNext (x : Fin s → ℝ) (t : Term s) (l : List (Term s)) :
    value x (mergeNext t l) = termValue x t + value x l := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    by_cases h : List.ofFn t.powers = List.ofFn a.powers
    · have hp : t.powers = a.powers := List.ofFn_inj.mp h
      rw [mergeNext, if_pos h, ih]
      simp only [value, termValue, Int.cast_add, hp]
      ring
    · rw [mergeNext, if_neg h, value, ih, value]

/-- Merge repeated monomials after sorting by their exponents. -/
def mergeTerms (l : List (Term s)) : List (Term s) :=
  match orderByPowers (List.finRange s) l with
  | [] => []
  | t :: r => mergeNext t r

theorem value_mergeTerms (x : Fin s → ℝ) (l : List (Term s)) :
    value x (mergeTerms l) = value x l := by
  rw [← value_orderByPowers x (List.finRange s) l]
  unfold mergeTerms
  cases orderByPowers (List.finRange s) l with
  | nil => rfl
  | cons t r => exact value_mergeNext x t r

private def slackTable (star : Fin s) (others : List (Fin s)) (D : ℕ) (l : List (Term s)) :
    List (Term (s+1)) :=
  mergeTerms (l.flatMap fun t => expand star others (D - (others.map t.powers).sum) (liftTerm t))

private theorem value_slackTable (u : ℝ) (x : Fin s → ℝ) (star : Fin s) (others : List (Fin s))
    (h : u + x star * (others.map x).sum = 1) (D : ℕ) (l : List (Term s)) :
    value (Fin.cons u x) (slackTable star others D l) = value x l := by
  rw [slackTable, value_mergeTerms]
  exact value_flatMap x _ _ l fun t => (value_expand u x star others h _ _).trans
    (termValue_lift u x t)

private def nonnegativeWithAnchor (D : ℕ) (l : List (Term (s+1))) : Bool :=
  l.all (fun t => decide (0 ≤ t.coefficient)) &&
    l.any (fun t => decide (0 < t.coefficient ∧ t.powers 0 = D ∧
      ∀ i : Fin s, t.powers i.succ = 0))

/-- Exact nonnegative expansion with a positive term depending only on the
slack variable. This is a finite check on the input coefficient table. -/
def check (star : Fin s) (others : List (Fin s)) (D : ℕ) (l : List (Term s)) : Bool :=
  nonnegativeWithAnchor D (slackTable star others D l)

/-- The same computable certificate works in any section dimension. Its
strict positivity proof permits zero original coordinates. -/
theorem value_pos_of_check (star : Fin s) (others : List (Fin s)) (D : ℕ) (l : List (Term s))
    (hc : check star others D l = true) (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hu : 0 < 1 - x star * (others.map x).sum) : 0 < value x l := by
  let u := 1 - x star * (others.map x).sum
  let y : Fin (s+1) → ℝ := Fin.cons u x
  let L := slackTable star others D l
  have hy (i : Fin (s+1)) : 0 ≤ y i := Fin.cases hu.le hx i
  have hL : (∀ t ∈ L, 0 ≤ t.coefficient) ∧
      ∃ t ∈ L, 0 < t.coefficient ∧ t.powers 0 = D ∧ ∀ i : Fin s, t.powers i.succ = 0 := by
    simpa only [check, nonnegativeWithAnchor, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      decide_eq_true_eq] using hc
  obtain ⟨t, ht, htpos, htD, htz⟩ := hL.2
  have htval : 0 < termValue y t := by
    rw [termValue, Fin.prod_univ_succ]
    simp only [htz, htD, pow_zero, Finset.prod_const_one, mul_one]
    exact mul_pos (by exact_mod_cast htpos) (pow_pos hu D)
  obtain ⟨l₁, l₂, hsplit⟩ := List.mem_iff_append.mp ht
  have hsum : 0 < value y L := by
    rw [hsplit, value_append, value]
    exact add_pos_of_nonneg_of_pos
      (value_nonneg y hy l₁ fun a ha => hL.1 a (hsplit.symm ▸ List.mem_append_left _ ha))
      (add_pos_of_pos_of_nonneg htval (value_nonneg y hy l₂ fun a ha =>
        hL.1 a (hsplit.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ ha))))
  have he : u + x star * (others.map x).sum = 1 := by dsimp [u]; ring
  exact (value_slackTable u x star others he D l) ▸ hsum

/-- A successful principal-slack certificate gives strict positivity on the
actual unitary budget of any finite section with the specified principal axes. -/
theorem evaluate_pos_of_check (U : Unitary4) (axes : Fin s ↪ Fin 13) (star : Fin s)
    (others : List (Fin s)) (D : ℕ) (l : List (Term s))
    (hstar : (axes star).val < 3) (hothers : ∀ i ∈ others, (axes i).val < 3)
    (hnot : star ∉ others) (hnodup : others.Nodup) (hc : check star others D l = true)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i * ordinaryCost (weight U) (axes i)) <
      -expectation (weight U) exceptional) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial l) := by
  have hu := unitary_slack_pos U axes star others.toFinset hstar
    (fun i hi => hothers i (List.mem_toFinset.mp hi)) (mt List.mem_toFinset.mp hnot) x hx hcost
  rw [List.sum_toFinset x hnodup] at hu
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact value_pos_of_check star others D l hc x hx hu

/-- The eight four-axis sections with principal-slack certificates. -/
def principalCases : Finset (Fin 40) := {2, 3, 4, 5, 7, 8, 9, 11}

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem checked (j : Fin 40) (hj : j ∈ principalCases) :
    (FourSectionData.axes j 0).val < 3 ∧ (FourSectionData.axes j 1).val < 3 ∧
      check 0 [1] 2 (FourSectionData.terms j) = true := by
  simp only [principalCases, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- The four-axis principal substitutions are strictly positive on the actual
unitary budget, including sections with zero ordinary coordinates. -/
theorem evaluate_pos (U : Unitary4) (j : Fin 40) (hj : j ∈ principalCases)
    (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcost : (∑ i, x i * ordinaryCost (weight U) (FourSectionData.axes j i)) <
      -expectation (weight U) exceptional) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (FourSectionData.terms j)) := by
  obtain ⟨hzero, hone, hc⟩ := checked j hj
  exact evaluate_pos_of_check U (FourSectionData.axes j) 0 [1] 2 _ hzero
    (fun i hi => (List.mem_singleton.mp hi).symm ▸ hone) (by decide) (by simp) hc x hx hcost

end OMA.MDO4.PrincipalSectionPositivity
