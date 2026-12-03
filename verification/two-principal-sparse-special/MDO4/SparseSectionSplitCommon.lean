import MDO4.SparseTermEncoding
import MDO4.GaleNumeratorBudget
import MDO4.PrincipalPairClosed

/-! Assignment extension and coefficient table identities for the exact sparse supports. -/
namespace OMA.MDO4.SparseSectionSplitCommon

open scoped BigOperators Matrix
open BlockGapRelabel (Mat rankTwoGap)
open SpectralOrbit (Perm)
open SectionPolynomial (Term value)
open CanonicalContactNormalization (axis ray)
open SevenContactTarget (positiveSupport)

theorem value_eq_sum (y : Fin 6 → ℝ) (l : List (Term 6)) :
    value y l = (l.map (fun t => (t.coefficient : ℝ)*(∏ i, y i^t.powers i))).sum := by
  induction l with
  | nil => rfl
  | cons t l ih => simp only [List.map_cons, List.sum_cons, value, ih]

private noncomputable def lift (axes : Fin 6 ↪ Fin 13) (y : Fin 6 → ℝ) (i : Fin 13) : ℝ :=
  ∑ a, if axes a = i then y a else 0

private theorem lift_nonneg (axes : Fin 6 ↪ Fin 13) (y : Fin 6 → ℝ) (hy : ∀ i, 0 ≤ y i) (i : Fin 13) :
    0 ≤ lift axes y i := Finset.sum_nonneg (fun a _ => by split <;> simp [hy])

private theorem lift_supported (axes : Fin 6 ↪ Fin 13) (y : Fin 6 → ℝ) :
    positiveSupport (lift axes y) ⊆ Finset.univ.map axes := by
  intro i hi
  by_contra! h
  have hz (a : Fin 6) : axes a ≠ i := fun he => h (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,he⟩)
  have hpos := (Finset.mem_filter.mp hi).2
  simp [lift, hz] at hpos

private theorem lift_apply (axes : Fin 6 ↪ Fin 13) (y : Fin 6 → ℝ) (a : Fin 6) : lift axes y (axes a) = y a := by
  unfold lift
  simp [axes.injective.eq_iff]

private theorem lift_sum (axes : Fin 6 ↪ Fin 13) (y : Fin 6 → ℝ) (f : Fin 13 → ℝ) :
    (∑ i, lift axes y i*f i) = ∑ a, y a*f (axes a) := by
  simp only [lift, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [eq_comm]

theorem spectral (axes : Fin 6 ↪ Fin 13) (q : (Fin 6 → ℝ) → ℝ)
    (identity : GaleNumeratorBudget.SectionIdentity axes q)
    (A : Mat) (M μ : ℝ) (y : Fin 6 → ℝ) (hA : A.rank ≤ 2) (hμ : 0 < μ)
    (hy : ∀ a, 0 ≤ y a) (hg : ∀ s : Perm, M-(∏ r, A r (s r)).re =
      μ*(ray s+∑ i, y i * axis (axes i) s)) : q y = 0 := by
  have hg' : PrincipalPairClosed.RawGap A M μ (lift axes y) := by
    intro s
    rw [lift_sum]
    exact hg s
  have hz := GaleNumeratorBudget.zero_of_realized axes identity A hA M μ hμ _ (lift_nonneg axes y hy)
    (lift_supported axes y) ((PrincipalPairClosed.rawGap_iff ..).mp hg')
  have he : lift axes y ∘ axes = y := funext (lift_apply axes y)
  rwa [he] at hz

end OMA.MDO4.SparseSectionSplitCommon
