import MDO4.CompactCheckedGenerators
import MDO4.CompactCoefficientExpressions
import MDO4.SixChamberMergedCosts
import MDO4.SixCrossedCosts

/-! Checked cost atoms whose sparse terms come from the scalar formula. -/

namespace OMA.MDO4.CompactBudgetCosts

open CheckedGenerator (Spec)
open SectionExpression (Expr)
open FiveChamberCertificate (constant coordinate scale sub)
open ContactOrbitData (axis)
open BudgetSymmetry (stabilizerUnitary)

variable {s m : ℕ}

private def embedded (axes : Fin s ↪ Fin 13) (labels : Fin m ↪ Fin 13) (r : Fin 24)
    (f : Fin m → Fin s) (hf : ∀ i, axis r (labels i) = axes (f i)) : Fin m ↪ Fin s :=
  ⟨f, by
    intro i j hij
    apply labels.injective
    apply (axis r).injective
    rw [hf i, hf j, hij]⟩

@[simp] private theorem embedded_apply (axes : Fin s ↪ Fin 13) (labels : Fin m ↪ Fin 13)
    (r : Fin 24) (f : Fin m → Fin s) (hf : ∀ i, axis r (labels i) = axes (f i)) (i : Fin m) :
    embedded axes labels r f hf i = f i := rfl

def mergedSpec (f : Fin 4 → Fin s) : Spec s := .explicit (SixChamberMergedCosts.merged f) false

theorem merged_proof (axes : Fin s ↪ Fin 13) (r : Fin 24) (f : Fin 4 → Fin s)
    (hf : ∀ i, axis r (SixChamberMergedCosts.labels i) = axes (f i)) : (mergedSpec f).Proof axes := by
  intro U x hx hc
  exact SixChamberMergedCosts.merged_nonneg U axes r (embedded axes _ r f hf) hf x hx hc

def shiftedCCFSpec (flip : Bool) (f : Fin 4 → Fin s) : Spec s :=
  .explicit (SixChamberMergedCosts.shifted flip f) true

theorem shiftedCCF_proof (axes : Fin s ↪ Fin 13) (flip : Bool) (r : Fin 24) (f : Fin 4 → Fin s)
    (hf : ∀ i, axis r (SixChamberMergedCosts.labels i) = axes (f i)) : (shiftedCCFSpec flip f).Proof axes := by
  intro U x hx hc
  exact SixChamberMergedCosts.shifted_pos U flip axes r (embedded axes _ r f hf) hf x hx hc

private def shiftedExpr (spectral : Bool) (a b c : Expr s) : Expr s :=
  let one := constant 1
  let aa := Expr.mul a a
  if spectral then
    .add (.add one a)
      (.add (.mul (.add (.add one a) aa) (.add b c)) (.mul (.mul (sub (.add one a) (scale 2 aa)) b) c))
  else
    .add (.mul (.add one b) (.add one c)) (.mul a (sub one (.mul b c)))

private theorem shiftedExpr_value {R : Type*} [CommRing R] (spectral : Bool) (a b c : Expr s) (x : Fin s → R) :
    (shiftedExpr spectral a b c).value x = SixDisjointCosts.shiftedFactor spectral (a.value x) (b.value x) (c.value x) := by
  cases spectral <;>
    simp [shiftedExpr, SixDisjointCosts.shiftedFactor, FiveFractionalBudget.spectralDff, FiveChamberCosts.crossed,
      Expr.value, pow_two, add_assoc]

private def tableSpec (e : Expr s) (strict : Bool) : Spec s :=
  .explicit (.table (CompactCoefficientExpressions.terms e)) strict

private theorem tableSpec_proof {axes : Fin s ↪ Fin 13} {e : Expr s} {strict : Bool}
    (h : (Spec.explicit e strict).Proof axes) : (tableSpec e strict).Proof axes := by
  intro U x hx hc
  simpa only [tableSpec, Spec.Proof, Expr.value, CompactCoefficientExpressions.value_terms] using h U x hx hc

def cffSpec (spectral : Bool) (f : Fin 3 → Fin s) : Spec s :=
  tableSpec (shiftedExpr spectral (coordinate (f 0)) (coordinate (f 1)) (coordinate (f 2))) true

theorem cff_proof (axes : Fin s ↪ Fin 13) (spectral : Bool) (r : Fin 24) (f : Fin 3 → Fin s)
    (hf : ∀ i, axis r (SixCrossedCosts.cffLabels i) = axes (f i)) : (cffSpec spectral f).Proof axes := by
  apply tableSpec_proof
  intro U x hx hc
  simpa only [embedded_apply, Spec.Proof, if_true, shiftedExpr_value,
    FiveChamberCertificate.coordinate_value] using
    SixCrossedCosts.cff_pos U spectral axes r (embedded axes _ r f hf) hf x hx hc

def shiftedCFFSpec (spectral : Bool) (f : Fin 4 → Fin s) : Spec s :=
  tableSpec (shiftedExpr spectral (coordinate (f 1)) (coordinate (f 2))
    (.add (coordinate (f 3)) (coordinate (f 0)))) true

theorem shiftedCFF_proof (axes : Fin s ↪ Fin 13) (spectral : Bool) (r : Fin 24) (f : Fin 4 → Fin s)
    (hf : ∀ i, axis r (SixCrossedCosts.shiftedLabels i) = axes (f i)) : (shiftedCFFSpec spectral f).Proof axes := by
  apply tableSpec_proof
  intro U x hx hc
  simpa only [embedded_apply, Spec.Proof, if_true, shiftedExpr_value, Expr.value,
    FiveChamberCertificate.coordinate_value] using
    SixCrossedCosts.shifted_pos U spectral axes r (embedded axes _ r f hf) hf x hx hc

def disjointLabels : Fin 6 ↪ Fin 13 := ⟨![0, 3, 4, 5, 9, 10], by decide +kernel⟩

private def singletonExpr (g : Fin 3) (b c : Expr s) : Expr s :=
  if g = 0 then b else if g = 1 then c else .add b c

private theorem singletonExpr_value {R : Type*} [CommRing R] (g : Fin 3) (b c : Expr s)
    (x : Fin s → R) : (singletonExpr g b c).value x =
      FiveFractionalBudget.singletonTotal g (b.value x) (c.value x) := by
  by_cases h₀ : g = 0
  · simp [singletonExpr, FiveFractionalBudget.singletonTotal, h₀]
  by_cases h₁ : g = 1
  · simp [singletonExpr, FiveFractionalBudget.singletonTotal, h₁]
  · simp [singletonExpr, FiveFractionalBudget.singletonTotal, h₀, h₁, Expr.value]

def shiftedDFFSpec (g : Fin 3) (spectral : Bool) (f : Fin 6 → Fin s) : Spec s :=
  tableSpec (shiftedExpr spectral (coordinate (f 0)) (coordinate (f 4))
    (.add (coordinate (f 5)) (singletonExpr g (coordinate (f 1)) (coordinate (f 2))))) true

theorem shiftedDFF_proof (axes : Fin s ↪ Fin 13) (g : Fin 3) (spectral : Bool) (r : Fin 24)
    (f : Fin 6 → Fin s) (hf : ∀ i, axis r (disjointLabels i) = axes (f i)) :
    (shiftedDFFSpec g spectral f).Proof axes := by
  apply tableSpec_proof
  intro U x hx hc
  have h := SectionEmbedding.restrict_budget U r disjointLabels axes (embedded axes _ r f hf) hf x hx hc
  rw [Fin.sum_univ_six] at h
  simp only [Function.comp_apply, embedded_apply] at h
  simpa only [Spec.Proof, if_true, shiftedExpr_value, Expr.value, singletonExpr_value,
    FiveChamberCertificate.coordinate_value] using
    SixDisjointCosts.shifted_pos (stabilizerUnitary r U) g spectral
      (hx (f 0)) (hx (f 1)) (hx (f 2)) (hx (f 3)) (hx (f 4)) (hx (f 5)) h

private def disjointExpr (n k : ℤ) (a l r b c : Expr s) : Expr s :=
  let v := Expr.add (scale k l) (scale n b)
  let w := Expr.add (scale k r) (scale n c)
  sub (.mul v w) (.mul (scale n a) (.add (.mul (.mul l b) w) (.mul (.mul r c) v)))

private theorem disjointExpr_value {R : Type*} [CommRing R] (n k : ℤ) (a l r b c : Expr s)
    (x : Fin s → R) : (disjointExpr n k a l r b c).value x =
      SixDisjointCosts.disjointFactor (a.value x) (l.value x) (r.value x) (b.value x) (c.value x) n k := by
  simp [disjointExpr, SixDisjointCosts.disjointFactor, Expr.value]

def disjointSpec (n k : ℤ) (f : Fin 6 → Fin s) : Spec s :=
  tableSpec (disjointExpr n k (coordinate (f 0)) (.add (coordinate (f 1)) (coordinate (f 2)))
    (coordinate (f 3)) (coordinate (f 4)) (coordinate (f 5))) false

theorem disjoint_proof (axes : Fin s ↪ Fin 13) (n k : ℤ) (hn : 0 < n) (hnk : n ≤ k)
    (r : Fin 24) (f : Fin 6 → Fin s) (hf : ∀ i, axis r (disjointLabels i) = axes (f i)) :
    (disjointSpec n k f).Proof axes := by
  apply tableSpec_proof
  intro U x hx hc
  have h := SectionEmbedding.restrict_budget U r disjointLabels axes (embedded axes _ r f hf) hf x hx hc
  rw [Fin.sum_univ_six] at h
  simp only [Function.comp_apply, embedded_apply] at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnk' : (n : ℝ) ≤ k := by exact_mod_cast hnk
  simpa only [Spec.Proof, Bool.false_eq_true, if_false, disjointExpr_value,
    Expr.value, FiveChamberCertificate.coordinate_value] using
    SixDisjointCosts.disjoint_nonneg (stabilizerUnitary r U) hn' hnk'
      (hx (f 0)) (hx (f 1)) (hx (f 2)) (hx (f 3)) (hx (f 4)) (hx (f 5)) h

end OMA.MDO4.CompactBudgetCosts
