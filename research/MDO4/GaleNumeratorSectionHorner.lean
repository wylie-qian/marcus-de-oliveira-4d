import MDO4.GaleNumeratorSectionFast
import MDO4.GaleSectionTreeHorner

/-! Check the signed numerator against a tree at the same power-of-two point. -/
namespace OMA.MDO4.GaleNumeratorSection

open SectionTree (Level)

variable {s : ℕ}

/-- Evaluate the represented table without constructing its list of terms. -/
def hornerTable (w : Fin (s+1) → ℕ) (bits : ℕ) (levels : Array Level) (root : ℕ) : ℤ :=
  GaleSectionTreeHorner.eval s (fun i => bits*w (Fin.ofNat (s+1) i)) levels root

theorem hornerTable_eq (w : Fin (s+1) → ℕ) (bits : ℕ) (levels : Array Level) (root : ℕ) :
    hornerTable w bits levels root = encodedTableValue w bits (SectionTree.terms s levels root) := by
  rw [hornerTable, GaleSectionTreeHorner.eval_eq, encodedTableValue_eq]
  congr 1
  funext i
  simp [integerPoint, Nat.one_shiftLeft]

/-- The exact comparison with the coefficient tree at a shifted integer point. -/
def hornerCheck (axes : Fin s → Fin 13) (levels : Array Level) (root : ℕ)
    (w : Fin (s+1) → ℕ) (bits : ℕ) : Bool :=
  let x := integerPoint w bits
  decide (fastNumerator axes x = (-12:ℤ)*12^10*(selectedCode axes).eval (Fin.snoc x 1)*
    hornerTable w bits levels root)

theorem hornerCheck_eq (axes : Fin s → Fin 13) (levels : Array Level) (root : ℕ)
    (w : Fin (s+1) → ℕ) (bits : ℕ) :
    hornerCheck axes levels root w bits = fastCheck axes (SectionTree.terms s levels root) w bits := by
  simp only [hornerCheck, hornerTable_eq, fastCheck]

end OMA.MDO4.GaleNumeratorSection
