import MDO4.SharedSingletonChart
import MDO4.LaurentHorner
import MDO4.SharedTailTables

/-! Coefficient and denominator certificates for the four-parameter charts in section 5. -/
namespace OMA.MDO4.CompactSharedCharts

open SectionPolynomial (Term)
open SharedSingletonChart (make powers)
open SharedSingletonCoordinates (Order)
open SharedPrincipal (Shape)
open SharedReciprocal (Branch)

/-- Read a rectangular table of natural numbers, in row-major order. -/
def digits {r c : ℕ} (bits code : ℕ) (i : Fin r) (j : Fin c) : ℕ :=
  (code >>> (bits*(c*i.val+j.val))) % 2^bits

/-- Each monomial of a positive factor has four two-bit exponents and a positive coefficient. -/
def factor (count bits code : ℕ) : List (Term 4) :=
  List.ofFn fun j : Fin count =>
    let word := (code >>> (bits*j.val)) % 2^bits
    ⟨(word/256 : ℕ),fun i => (word >>> (2*i.val)) % 4⟩

structure Data (m : ℕ) where
  row : Fin m → List (Term 4)
  numerator : Fin 6 → Fin m → ℕ
  denominator : Fin 6 → Fin m → ℕ
  coordinateBox : Fin 6 → Fin 4 → ℕ
  coordinateWidth : Fin 6 → ℕ
  clearing : Fin 8 → Fin m → ℕ
  box : Fin 8 → Fin 4 → ℕ
  width : Fin 8 → ℕ
  shape : Fin 8 → ℕ

variable {m : ℕ}

def chart (a : Data m) := make a.row a.numerator a.denominator

private def q (b : Branch) (k : Fin 8) := SharedTailTables.table b (powers k).1 (powers k).2

private def tree (a : Data m) (b : Branch) (k : Fin 8) :=
  LaurentHorner.build (chart a) (a.clearing k) (q b k) (a.shape k)

def plain (a : Data m) (b : Branch) (k : Fin 8) : Bool :=
  SharedSingletonChart.checkSection (chart a) (a.clearing k) (q b k) (a.box k) (a.width k)

def horner (a : Data m) (b : Branch) (k : Fin 8) : Bool :=
  LaurentHorner.checkSign (chart a) (a.clearing k) (q b k) (tree a b k) (a.box k) (a.width k)

theorem plain_checked (a : Data m) (b : Branch) (k : Fin 8)
    (h₁ : (q b k).all (fun t => decide (LaurentSection.termBound (chart a) (a.clearing k) t)) = true)
    (hb : SectionExpression.checkBounds (a.box k) (a.width k)
      (LaurentSection.cleared (chart a) (a.clearing k) (q b k)) = true)
    (h₄ : PackedSignCertificate.checkBox (a.box k) (a.width k)
      (LaurentFastValue.evaluate (chart a) (a.clearing k) (q b k)) = true) : plain a b k = true := by
  simp only [SectionExpression.checkBounds, Bool.and_eq_true] at hb
  simp only [plain, SharedSingletonChart.checkSection, SectionExpression.checkNonnegativeAtWith,
    Bool.and_eq_true]
  exact ⟨h₁, hb.1, hb.2, h₄⟩

theorem horner_checked (a : Data m) (b : Branch) (k : Fin 8)
    (h₁ : (q b k).all (fun t => decide (LaurentSection.termBound (chart a) (a.clearing k) t)) = true)
    (h₂ : LaurentHorner.checkTree (chart a) (a.clearing k) (q b k) (tree a b k) = true)
    (hb : SectionExpression.checkBounds (a.box k) (a.width k) ((tree a b k).expression (chart a)) = true)
    (h₅ : PackedSignCertificate.checkBox (a.box k) (a.width k)
      (fun z => (tree a b k).integerValue fun j => ((chart a).factor j).value z) = true) :
    horner a b k = true := by
  simp only [SectionExpression.checkBounds, Bool.and_eq_true] at hb
  simp only [horner, LaurentHorner.checkSign, SectionExpression.checkNonnegativeAtWith, Bool.and_eq_true]
  exact ⟨h₁, h₂, hb.1, hb.2, h₅⟩

def signTest (a : Data m) (b : Branch) (k : Fin 8) : Bool :=
  match b with
  | .low => plain a .low k
  | .middle => horner a .middle k
  | .high => plain a .high k

theorem signs {o : Order} {sh : Shape} {b : Branch} (a : Data m)
    (hs : ∀ s, SharedParameterSupport.Valid o sh b s → ∀ j, SharedParameterSupport.survives (a.row j) s = true)
    (hc : ∀ i, SharedSingletonChart.checkCoordinate o sh b (chart a) i (a.coordinateBox i) (a.coordinateWidth i) = true)
    (ht : ∀ k, signTest a b k = true) : SharedSingletonChart.Signs o sh b := by
  intro x y z h hx k
  have hp := SharedSingletonChart.positive_factors h a.row hs
  have hr := SharedSingletonChart.represents h hx (chart a) hp a.coordinateBox a.coordinateWidth hc
  have hz := SharedParameterSupport.joined_nonneg h
  rw [← SharedTailTables.table_eq]
  cases b with
  | low => exact SharedSingletonChart.nonneg _ _ _ _ _ (ht k) hz hp hr
  | middle => exact LaurentHorner.nonneg _ _ _ _ _ _ (ht k) hz hp hr
  | high => exact SharedSingletonChart.nonneg _ _ _ _ _ (ht k) hz hp hr

end OMA.MDO4.CompactSharedCharts
