import MDO4.SharedSingletonCoordinates

/-! Strictly positive monomials on parameter faces of the shared-singleton charts. -/
namespace OMA.MDO4.SharedParameterSupport

open SharedSingletonCoordinates (Order Parameters index sortedPoint upper lower)
open SharedPrincipal (Shape point)
open SharedReciprocal (Branch)
open SectionPolynomial (Term value)

def joined (y z : Fin 3 → ℝ) : Fin 4 → ℝ := ![y 0,y 1,y 2,z 0]

def gap (o : Order) (sh : Shape) (s : Finset (Fin 4)) : Prop :=
  match o,sh with
  | .bac,.smallTwo => 0 ∈ s
  | .bac,_ => 1 ∈ s
  | .acb,.smallTwo => 1 ∈ s
  | .abc,.smallTwo => 0 ∈ s ∨ 1 ∈ s
  | _,_ => True

instance (o : Order) (sh : Shape) (s : Finset (Fin 4)) : Decidable (gap o sh s) := by
  cases o <;> cases sh <;> unfold gap <;> infer_instance

def Valid (o : Order) (sh : Shape) (b : Branch) (s : Finset (Fin 4)) : Prop :=
  2 ∈ s ∧ (b = .high → 3 ∈ s) ∧ (b = .middle → gap o sh s)

instance (o : Order) (sh : Shape) (b : Branch) (s : Finset (Fin 4)) : Decidable (Valid o sh b s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem joined_nonneg {o sh b x y z} (h : Parameters o sh b x y z) (i : Fin 4) :
    0 ≤ joined y z i := by
  fin_cases i <;> first | exact h.principalNonneg _ | exact h.reciprocalNonneg _

private theorem gap_of_middle {o sh x y z} (h : Parameters o sh .middle x y z) :
    gap o sh (Finset.univ.filter (fun i => 0 < joined y z i)) := by
  have hgap := h.reciprocal.1
  have hne : x 0 ≠ x 2 := by
    intro he
    have eqn : upper x = lower x := by simp [upper,lower,he,add_comm]
    rw [eqn,sub_self] at hgap
    exact lt_irrefl _ hgap
  have eqn (i : Fin 3) := congrFun h.principal i
  have hx := h.principalNonneg 0
  have hy := h.principalNonneg 1
  cases o <;> cases sh <;> simp only [gap,Finset.mem_filter,Finset.mem_univ,true_and]
  all_goals
    by_contra! hz
    apply hne
    have c0 := eqn 0
    have c1 := eqn 1
    have c2 := eqn 2
    simp only [sortedPoint,Function.comp_apply,index,SharedSingletonBudget.main,
      Function.Embedding.coeFn_mk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at c0 c1 c2
    dsimp [point,joined] at hz c0 c1 c2
    first
    | obtain ⟨h₀,h₁⟩ := hz
      have ex := le_antisymm h₀ hx
      have ey := le_antisymm h₁ hy
      simp [ex,ey] at c0 c1 c2
      linarith only [c0,c1,c2]
    | have ex := le_antisymm hz hx
      simp [ex] at c0 c1 c2
      linarith only [c0,c1,c2]
    | have ey := le_antisymm hz hy
      simp [ey] at c0 c1 c2
      linarith only [c0,c1,c2]

theorem valid {o sh b x y z} (h : Parameters o sh b x y z) :
    Valid o sh b (Finset.univ.filter (fun i => 0 < joined y z i)) := by
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.lastPositive⟩,?_,?_⟩
  · rintro rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.reciprocal.1⟩
  · rintro rfl
    exact gap_of_middle h

variable {n : ℕ}

def survives (l : List (Term n)) (s : Finset (Fin n)) : Bool :=
  l.all (fun t => decide (0 ≤ t.coefficient)) &&
    l.any (fun t => decide (0 < t.coefficient ∧ ∀ i : Fin n, t.powers i ≠ 0 → i ∈ s))

theorem positive {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (s : Finset (Fin n)) (hs : ∀ i ∈ s, 0 < v i)
    (l : List (Term n)) (h : survives l s = true) : 0 < value v l := by
  simp only [survives,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨hn,t,ht,hc,hp⟩ := h
  induction l with
  | nil => simp at ht
  | cons u l ih =>
    have hl (a : Term n) (ha : a ∈ l) := hn a (List.mem_cons_of_mem _ ha)
    rcases List.mem_cons.mp ht with eqn | hmem
    · subst u
      have hprod : 0 < ∏ i, v i^t.powers i := by
        apply Finset.prod_pos
        intro i _
        by_cases hzero : t.powers i = 0
        · simp [hzero]
        · exact pow_pos (hs i (hp i hzero)) _
      exact add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast hc) hprod) (SectionPolynomial.value_nonneg v hv l hl)
    · have hcons := hn u List.mem_cons_self
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (by exact_mod_cast hcons) (Finset.prod_nonneg fun i _ => pow_nonneg (hv i) _))
        (ih hl hmem)

end OMA.MDO4.SharedParameterSupport
