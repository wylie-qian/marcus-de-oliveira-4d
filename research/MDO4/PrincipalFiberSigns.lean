import MDO4.CompactPrincipalSigns
import MDO4.PrincipalCharts

/-! Read principal fibers from a section table and check their signs on the budget charts. -/
namespace OMA.MDO4.PrincipalFiberSigns

open scoped BigOperators
open SectionPolynomial (Term value)
open ProjectiveSection (Chart Represents)

variable {m n k : ℕ}

private def tail (p : Fin m ↪ Fin n) (t : Term n) (i : Fin n) : ℕ :=
  if i ∈ Finset.univ.map p then 0 else t.powers i

private abbrev Piece (m : ℕ) := List ℕ × List (Term m)

private def zeroKey (n : ℕ) : List ℕ := List.replicate n 0

private def insertTerm (e : List ℕ) (t : Term m) : List (Piece m) → List (Piece m)
  | [] => [(e, [t])]
  | (f, ts) :: rest =>
    if e = f then (f, t :: ts) :: rest else (f, ts) :: insertTerm e t rest

private def group (p : Fin m ↪ Fin n) : List (Term n) → List (Piece m)
  | [] => [(zeroKey n, [])]
  | t :: l => insertTerm (List.ofFn (tail p t)) ⟨t.coefficient, t.powers ∘ p⟩ (group p l)

private def monomial {R : Type*} [CommRing R] (x : Fin n → R) (e : Fin n → ℕ) : R :=
  ∏ i, x i ^ e i

private def keyMonomial {R : Type*} [CommRing R] (x : Fin n → R) (e : List ℕ) : R :=
  monomial x fun i => e[i.val]?.getD 0

private theorem monomial_split {R : Type*} [CommRing R] (p : Fin m ↪ Fin n) (t : Term n) (x : Fin n → R) :
    monomial x t.powers = monomial x (tail p t) * monomial (x ∘ p) (t.powers ∘ p) := by
  let S := Finset.univ.map p
  let f (i : Fin n) := x i ^ (if i ∈ S then t.powers i else 0)
  have hf : (∏ i ∈ S, f i) = ∏ i, f i :=
    Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => by simp [f, hi])
  have hS : (∏ i, f i) = monomial (x ∘ p) (t.powers ∘ p) := by
    rw [← hf]
    simp only [S, Finset.prod_map, monomial, Function.comp_apply]
    exact Finset.prod_congr rfl (fun i _ => by simp [f, S])
  rw [← hS]
  simp only [monomial, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => by
    change x i ^ t.powers i = x i ^ (if i ∈ S then 0 else t.powers i) * f i
    by_cases hi : i ∈ S <;> simp [f, hi])

private def contribution {R : Type*} [CommRing R] (x : Fin n → R) (y : Fin m → R) (z : Piece m) : R :=
  keyMonomial x z.1 * value y z.2

private theorem insert_value {R : Type*} [CommRing R] (x : Fin n → R) (y : Fin m → R)
    (e : List ℕ) (t : Term m) (g : List (Piece m)) :
    ((insertTerm e t g).map (contribution x y)).sum =
      keyMonomial x e * ((t.coefficient : R) * monomial y t.powers) + (g.map (contribution x y)).sum := by
  induction g with
  | nil => simp [insertTerm, contribution, value, monomial]
  | cons z zs ih =>
    rcases z with ⟨f, ts⟩
    by_cases h : e = f
    · subst f
      simp [insertTerm, contribution, value, monomial, mul_add, add_assoc]
    · simp [insertTerm, h, contribution, ih, add_left_comm]

private theorem value_group {R : Type*} [CommRing R] (p : Fin m ↪ Fin n) (l : List (Term n))
    (x : Fin n → R) : value x l = ((group p l).map (contribution x (x ∘ p))).sum := by
  induction l with
  | nil => simp [group, contribution, value]
  | cons t l ih =>
    rw [group, insert_value, ← ih, value]
    have h : keyMonomial x (List.ofFn (tail p t)) = monomial x (tail p t) := by
      simp [keyMonomial, monomial]
    rw [h]
    replace h := monomial_split p t x
    unfold monomial at *
    rw [h]
    ac_rfl

private theorem zero_head (p : Fin m ↪ Fin n) (l : List (Term n)) :
    ∃ ts rest, group p l = (zeroKey n, ts) :: rest := by
  induction l with
  | nil => exact ⟨[], [], rfl⟩
  | cons t l ih =>
    obtain ⟨ts, rest, hg⟩ := ih
    rw [group, hg, insertTerm]
    split
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩

private def degree (l : List (Term m)) : ℕ := l.foldl (fun d t => max d (∑ i, t.powers i)) 0

private def box (bounds : Fin m → ℕ) (d : ℕ) (i : Fin m) : ℕ := d * bounds i

private def checkOnChart (width r : ℕ) (c : Chart m) (bounds : Fin m → ℕ) (l : List (Term m)) : Bool :=
  CompactPrincipalSigns.check (degree l) width r (box bounds (degree l)) c l

private def checkPiece (n width : ℕ) (c : Chart m) (bounds : Fin m → ℕ) (z : Piece m) : Bool :=
  if z.1 = zeroKey n then checkOnChart width 1 c bounds z.2
  else z.2.all (fun t => decide (0 ≤ t.coefficient)) ||
    checkOnChart width 0 c bounds z.2

/-- The zero-tail fiber supplies the strict anchor. -/
def check (p : Fin m ↪ Fin n) (width : ℕ) (c : Chart m) (bounds : Fin m → ℕ) (l : List (Term n)) : Bool :=
  (group p l).all (checkPiece n width c bounds)

theorem value_pos (p : Fin m ↪ Fin n) (charts : Fin k → Chart m) (bounds : Fin k → Fin m → ℕ)
    (width : ℕ) (l : List (Term n))
    (hc : ∀ j, check p width (charts j) (bounds j) l = true) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cover : ∃ j y, (∀ i, 0 ≤ y i) ∧ Represents (charts j) (x ∘ p) y) : 0 < value x l := by
  obtain ⟨j,y,hy,h⟩ := cover
  have hden (ts : List (Term m)) := pow_pos h.1 (degree ts)
  have hcert := List.all_eq_true.mp (hc j)
  have hb (r : ℕ) (ts : List (Term m)) (hh : checkOnChart width r (charts j) (bounds j) ts = true) :=
    CompactPrincipalSigns.bound (degree ts) width r (box (bounds j) (degree ts)) (charts j) ts hh (x ∘ p) y hy h
  have hnn (z : Piece m) (hz : z ∈ group p l) : 0 ≤ contribution x (x ∘ p) z := by
    have hm : 0 ≤ keyMonomial x z.1 := by
      unfold keyMonomial monomial
      exact Finset.prod_nonneg (fun i _ => pow_nonneg (hx i) _)
    unfold contribution
    apply mul_nonneg hm
    have ht := hcert z hz
    by_cases he : z.1 = zeroKey n
    · have hk := hb 1 z.2 (by simpa only [checkPiece, if_pos he] using ht)
      exact (mul_nonneg_iff_of_pos_left (hden z.2)).mp (le_trans (by norm_num) hk)
    · simp only [checkPiece, if_neg he, Bool.or_eq_true] at ht
      rcases ht with hterm | hchart
      · exact SectionPolynomial.value_nonneg (x ∘ p) (fun i => hx (p i)) _ (by
          simpa only [List.all_eq_true, decide_eq_true_eq] using hterm)
      · apply (mul_nonneg_iff_of_pos_left (hden z.2)).mp
        simpa using hb 0 z.2 hchart
  obtain ⟨ts, rest, hg⟩ := zero_head p l
  have ht := hcert (zeroKey n, ts) (by rw [hg]; exact List.mem_cons_self)
  have hpos : 0 < value (x ∘ p) ts := by
    apply (mul_pos_iff_of_pos_left (hden ts)).mp
    have hh := hb 1 ts (by simpa [checkPiece] using ht)
    exact lt_of_lt_of_le zero_lt_one (by simpa using hh)
  have hzero : keyMonomial x (zeroKey n) = 1 := by simp [keyMonomial, zeroKey, monomial]
  rw [value_group p l x, hg, List.map_cons, List.sum_cons]
  apply add_pos_of_pos_of_nonneg (by simpa [contribution, hzero] using hpos)
  apply List.sum_nonneg
  intro v hv
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
  apply hnn
  rw [hg]
  exact List.mem_cons_of_mem _ hz

def threeBounds (j : Fin 7) (i : Fin 3) : ℕ := if j.val = 4+i.val then 2 else 1
def twoBounds (j : Fin 4) (i : Fin 2) : ℕ := if j.val = 2+i.val then 2 else 1

theorem three_pos (axes : Fin n ↪ Fin 13) (p : Fin 3 ↪ Fin n)
    (hp : ∀ i, ContactOrbitData.axis 0 (PrincipalCharts.firstThree i) = axes (p i))
    (width : ℕ) (l : List (Term n)) (hc : ∀ j, check p width (PrincipalCharts.three j) (threeBounds j) l = true) :
    SectionFactorBudget.PositiveOnBudget axes l := by
  intro U x hx hb
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  apply value_pos p PrincipalCharts.three threeBounds width l hc x hx
  exact PrincipalCharts.unitary_three (BudgetSymmetry.stabilizerUnitary 0 U) (x ∘ p) (fun j => hx (p j))
    (SectionEmbedding.restrict_budget U 0 PrincipalCharts.firstThree axes p hp x hx hb)

theorem two_pos (axes : Fin n ↪ Fin 13) (p : Fin 2 ↪ Fin n)
    (hp : ∀ i, ContactOrbitData.axis 0 (PrincipalCharts.firstTwo i) = axes (p i))
    (width : ℕ) (l : List (Term n)) (hc : ∀ j, check p width (PrincipalCharts.two j) (twoBounds j) l = true) :
    SectionFactorBudget.PositiveOnBudget axes l := by
  intro U x hx hb
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  apply value_pos p PrincipalCharts.two twoBounds width l hc x hx
  exact PrincipalCharts.unitary_two (BudgetSymmetry.stabilizerUnitary 0 U) (x ∘ p) (fun j => hx (p j))
    (SectionEmbedding.restrict_budget U 0 PrincipalCharts.firstTwo axes p hp x hx hb)

end OMA.MDO4.PrincipalFiberSigns
