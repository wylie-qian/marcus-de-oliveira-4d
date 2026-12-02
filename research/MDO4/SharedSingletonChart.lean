import MDO4.SharedSingletonFormulas
import MDO4.LaurentFastValue

/-! Check the coordinate identities and the eight crossed coefficients in a shared-singleton chart. -/
namespace OMA.MDO4.SharedSingletonChart

open SectionPolynomial (Term value)
open SectionExpression (Expr)
open LaurentSection (Chart factors scalarProduct Represents cleared)
open SharedSingletonFormulas (formulas)
open SharedSingletonCoordinates (Order Parameters)
open SharedParameterSupport (joined Valid survives)
open SharedSingletonTail (amplitudes coefficient)
open SharedPrincipal (Shape)
open SharedReciprocal (Branch)

variable {m : ℕ}

def make (row : Fin m → List (Term 4)) (num den : Fin 6 → Fin m → ℕ) : Chart 6 4 m :=
  ⟨fun j => .table (row j),num,den⟩

theorem positive_factors {o sh b x y z} (h : Parameters o sh b x y z) (row : Fin m → List (Term 4))
    (test : ∀ s, Valid o sh b s → ∀ j, survives (row j) s = true) (j : Fin m) :
    0 < value (joined y z) (row j) := by
  let s := Finset.univ.filter (fun i => 0 < joined y z i)
  exact SharedParameterSupport.positive (SharedParameterSupport.joined_nonneg h) s
    (fun _ hi => (Finset.mem_filter.mp hi).2) _ (test s (SharedParameterSupport.valid h) j)

def checkCoordinate (o : Order) (sh : Shape) (b : Branch) (c : Chart 6 4 m) (i : Fin 6)
    (box : Fin 4 → ℕ) (width : ℕ) : Bool :=
  let q := formulas o sh b i
  SectionExpression.checkMixedSlices box width
    (.mul q.num (factors c (c.denominator i))) (.mul q.den (factors c (c.numerator i)))

theorem represents {o sh b x y z} (h : Parameters o sh b x y z) (hx : ∀ i, 0 < x i)
    (c : Chart 6 4 m) (hf : ∀ j, 0 < (c.factor j).value (joined y z))
    (box : Fin 6 → Fin 4 → ℕ) (width : Fin 6 → ℕ)
    (test : ∀ i, checkCoordinate o sh b c i (box i) (width i) = true) :
    Represents c (amplitudes b x (z 0)) (joined y z) := by
  refine ⟨fun i => Finset.prod_pos (fun j _ => pow_pos (hf j) (c.denominator i j)),?_⟩
  intro i
  have hq := SharedSingletonFormulas.represents h hx i
  have he := SectionExpression.value_eq_of_checkMixedSlices (box i) (width i) _ _ (test i) (joined y z)
  simpa only [LaurentSection.factors_value] using hq.cross (factors c (c.numerator i))
    (factors c (c.denominator i)) he

def checkSection (c : Chart 6 4 m) (d : Fin m → ℕ) (q : List (Term 6))
    (box : Fin 4 → ℕ) (width : ℕ) : Bool :=
  q.all (fun t => decide (LaurentSection.termBound c d t)) &&
    SectionExpression.checkNonnegativeAtWith box width (cleared c d q) (LaurentFastValue.evaluate c d q)

theorem nonneg (c : Chart 6 4 m) (d : Fin m → ℕ) (q : List (Term 6)) (box : Fin 4 → ℕ) (width : ℕ)
    (test : checkSection c d q box width = true) {v : Fin 6 → ℝ} {z : Fin 4 → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hf : ∀ j, 0 < (c.factor j).value z) (h : Represents c v z) :
    0 ≤ value v q := by
  simp only [checkSection,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at test
  have hp := SectionExpression.nonneg_of_checkNonnegativeAtWith box width _ _ (LaurentFastValue.evaluate_eq c d q) test.2 z hz
  rw [LaurentSection.cleared_value c d q v z h test.1] at hp
  exact nonneg_of_mul_nonneg_right hp (Finset.prod_pos fun j _ => pow_pos (hf j) (d j))

def powers : Fin 8 → Fin 3 × Fin 3 := ![(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]

theorem covers (i j : Fin 3) (h : (i,j) ≠ (0,0)) : ∃ k, powers k = (i,j) :=
  (by decide +kernel : ∀ a b : Fin 3, (a,b) ≠ (0,0) → ∃ k, powers k = (a,b)) i j h

def Signs (o : Order) (sh : Shape) (b : Branch) : Prop :=
  ∀ {x y z}, Parameters o sh b x y z → (∀ i, 0 < x i) →
  ∀ k, 0 ≤ value (amplitudes b x (z 0)) (coefficient b (powers k).1 (powers k).2)

end OMA.MDO4.SharedSingletonChart
