import MDO4.FiveChamberCertificate
import MDO4.FiveChamberCosts
import MDO4.PrincipalSectionPositivity
import MDO4.SectionEmbedding

/-! Positive matching divisors and nonnegative cost generators under physical relabeling. -/

namespace OMA.MDO4.FiveChamberGenerators

open scoped BigOperators Matrix
open SectionExpression (Expr)
open FiveChamberCertificate (constant coordinate scale sub)
open BlockGapCoordinates (ordinaryCost expectation exceptional)
open SpectralOrbit (Unitary4)
open SectionPolynomial (Term value)
open SectionFactorBudget (PositiveOnBudget)
open SectionEmbedding (restrict_budget liftTable)
open ContactOrbitData (axis)
open BudgetSymmetry (stabilizerUnitary)

variable {s m : ℕ}

def differenceSquare (i j : Fin s) (a b : ℤ) : Expr s :=
  let d := sub (scale a (coordinate i)) (scale b (coordinate j))
  .mul d d

theorem differenceSquare_nonneg (x : Fin s → ℝ) (i j : Fin s) (a b : ℤ) :
    0 ≤ (differenceSquare i j a b).value x := by
  simp only [differenceSquare, Expr.value]
  exact mul_self_nonneg _

def slack (i j : Fin s) : Expr s :=
  sub (constant 1) (.mul (coordinate i) (coordinate j))

theorem slack_pos (U : Unitary4) (axes : Fin s ↪ Fin 13) (i j : Fin s)
    (hi : (axes i).val < 3) (hj : (axes j).val < 3) (hij : i ≠ j)
    (x : Fin s → ℝ) (hx : ∀ k, 0 ≤ x k)
    (hc : (∑ k, x k * ordinaryCost (weight U) (axes k)) < -expectation (weight U) exceptional) :
    0 < (slack i j).value x := by
  have h := PrincipalSectionPositivity.unitary_slack_pos U axes i {j} hi
    (fun k hk => (Finset.mem_singleton.mp hk).symm ▸ hj) (by simpa using hij) x hx hc
  simpa only [slack, FiveChamberCertificate.sub_value, FiveChamberCertificate.constant_value,
    Expr.value, FiveChamberCertificate.coordinate_value, Int.cast_one, Finset.sum_singleton] using h

def dcfLabels : Fin 3 ↪ Fin 13 := ⟨![0,3,9], by decide +kernel⟩

def dffLabels : Fin 3 ↪ Fin 13 := ⟨![0,9,10], by decide +kernel⟩

def ccfLabels : Fin 3 ↪ Fin 13 := ⟨![9,3,4], by decide +kernel⟩

def dcf (f : Fin 3 → Fin s) : Expr s :=
  sub (.add (coordinate (f 1)) (coordinate (f 2)))
    (.mul (.mul (coordinate (f 0)) (coordinate (f 1))) (coordinate (f 2)))

def crossed (f : Fin 3 → Fin s) : Expr s :=
  let a := coordinate (f 0)
  let b := coordinate (f 1)
  let c := coordinate (f 2)
  let one := constant 1
  .add (.mul (.add one b) (.add one c)) (.mul a (sub one (.mul b c)))

@[simp] theorem dcf_value (f : Fin 3 → Fin s) (x : Fin s → ℝ) :
    (dcf f).value x = FiveChamberCosts.joint (x (f 0)) (x (f 1)) (x (f 2)) := by
  simp [dcf, Expr.value, FiveChamberCosts.joint]

@[simp] theorem crossed_value (f : Fin 3 → Fin s) (x : Fin s → ℝ) :
    (crossed f).value x = FiveChamberCosts.crossed (x (f 0)) (x (f 1)) (x (f 2)) := by
  simp [crossed, Expr.value, FiveChamberCosts.crossed]

theorem dcf_nonneg (U : Unitary4) (axes : Fin s ↪ Fin 13) (r : Fin 24)
    (f : Fin 3 ↪ Fin s) (hf : ∀ i, axis r (dcfLabels i) = axes (f i))
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    0 ≤ (dcf f).value x := by
  have h := restrict_budget U r dcfLabels axes f hf x hx hc
  rw [Fin.sum_univ_three] at h
  rw [dcf_value]
  exact FiveChamberCosts.dcf_nonneg (stabilizerUnitary r U) (hx _) (hx _) (hx _) h

theorem dff_pos (U : Unitary4) (axes : Fin s ↪ Fin 13) (r : Fin 24)
    (f : Fin 3 ↪ Fin s) (hf : ∀ i, axis r (dffLabels i) = axes (f i))
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    0 < (crossed f).value x := by
  have h := restrict_budget U r dffLabels axes f hf x hx hc
  rw [Fin.sum_univ_three] at h
  rw [crossed_value]
  exact FiveChamberCosts.dff_pos (stabilizerUnitary r U) (hx _) (hx _) (hx _) h

theorem ccf_pos (U : Unitary4) (axes : Fin s ↪ Fin 13) (r : Fin 24)
    (f : Fin 3 ↪ Fin s) (hf : ∀ i, axis r (ccfLabels i) = axes (f i))
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    0 < (crossed f).value x := by
  have h := restrict_budget U r ccfLabels axes f hf x hx hc
  rw [Fin.sum_univ_three] at h
  rw [crossed_value]
  exact FiveChamberCosts.ccf_pos (stabilizerUnitary r U) (hx _) (hx _) (hx _) h

/-- A positive face factor is a strict generator in every larger support
having the indicated physical embedding. -/
theorem lift_pos (U : Unitary4) (r : Fin 24) (lower : Fin m ↪ Fin 13) (upper : Fin s ↪ Fin 13)
    (f : Fin m → Fin s) (hf : Function.Injective f) (haxes : ∀ i, axis r (lower i) = upper (f i))
    (g : List (Term m)) (hg : PositiveOnBudget lower g)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (upper i)) < -expectation (weight U) exceptional) :
    0 < (Expr.table (liftTable f g)).value x := by
  have hp := SectionEmbedding.positive_lift r lower upper f hf haxes g hg U x hx hc
  simpa only [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, Expr.value] using hp

end OMA.MDO4.FiveChamberGenerators
