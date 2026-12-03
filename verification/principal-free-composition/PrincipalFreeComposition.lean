import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
import MDO4.PrincipalPairRegistry
import MDO4.PrincipalRow98Cover
import MDO4.PrincipalRow99Cover
import MDO4.PrincipalRow100Cover
import MDO4.PrincipalSparseSingleton
import MDO4.ManySingletonNormalize
import MDO4.ManySingletonPositive
import MDO4.ManySingletonClosed
import MDO4.Row96ClosedLeaf

/-! Compose all three singleton-count families at the original zero-principal target. -/

namespace OMA.MDO4.CanonicalSingletonLeaf

open scoped BigOperators Matrix
open BlockGapCoordinates (ordinary exceptional expectation ordinaryCost)
open BlockGapRelabel (Mat rankTwoGap)
open SpectralOrbit (Perm Unitary4)
open RelaxedOrders (permutation)
open SevenContactTarget (positiveSupport)
open CanonicalContactNormalization (ray axis ordinary_at exceptional_at mean_ray)

theorem certified (V : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ s : Perm, M - (∏ r, A r (s r)).re = μ * (ray s + ∑ i, x i * axis i s))
    (hcard : (positiveSupport x).card ≤ 6)
    (hneg : (∑ s, ray s * weight V s) < 0)
    (hprincipal : (Finset.univ.filter (fun i : Fin 13 => i.val < 3 ∧ 0 < x i)).card = 0)
    (hsingle : (positiveSupport x ∩ PrincipalSparseSingleton.singletonAxes).card ≤ 1) :
    -(∑ s, ray s * weight V s) ≤ ∑ i, x i * ordinaryCost (weight V) i := by
  classical
  let S := positiveSupport x
  have he := Finset.card_eq_zero.mp hprincipal
  have hfree (i : Fin 13) (hi : i ∈ S) : 3 ≤ i.val := by
    by_contra! hsmall
    change i ∈ Finset.univ.filter (fun j => 0 < x j) at hi
    have hit : i ∈ Finset.univ.filter (fun j : Fin 13 => j.val < 3 ∧ 0 < x j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsmall, (Finset.mem_filter.mp hi).2⟩
    rw [he] at hit
    exact Finset.notMem_empty i hit
  have hbudget := PrincipalSparseSingleton.budget S hfree hsingle hcard
  have hgap (q : Fin 24) : rankTwoGap A M q = μ * (exceptional q + ∑ i, x i * ordinary i q) := by
    have hq := hg (permutation q)
    change rankTwoGap A M q = μ * (ray (permutation q) + ∑ i, x i * axis i (permutation q)) at hq
    rw [← exceptional_at] at hq
    simp_rw [← ordinary_at] at hq
    exact hq
  have result := hbudget V A M μ x hA hμ hx hgap rfl ((mean_ray V).symm ▸ hneg)
  rwa [mean_ray] at result

end OMA.MDO4.CanonicalSingletonLeaf

namespace OMA.MDO4.PrincipalFreeComposition

private theorem two : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.main PrincipalPairRegistry.normalize
    (PrincipalPairClosed.rawClosed_of_budget PrincipalRow98Cover.budget)
    (PrincipalPairClosed.rawClosed_of_budget PrincipalRow99Cover.budget)
    (PrincipalPairClosed.rawClosed_of_budget PrincipalRow100Cover.budget)

private theorem three_or_four : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.main ManySingletonNormalize.normalize
    (_root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.main ManySingletonClosed.closed93 ManySingletonClosed.closed94)
    ManySingletonPositive.closed Row96ClosedLeaf.certified

theorem certified : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 :=
  _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.main CanonicalSingletonLeaf.certified two three_or_four

end OMA.MDO4.PrincipalFreeComposition

theorem OMA.solution : _root_.OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := OMA.MDO4.PrincipalFreeComposition.certified

#check OMA.solution
#print axioms OMA.solution
