import MDO4.CompactCheckedGenerators

/-! A product recipe reuses the signs of its indexed atoms in the genuine unitary budget. -/

namespace OMA.MDO4.CompactGeneratorProducts

open CheckedGenerator (Spec proofs)
open CompactChamberTable (Certificate)

variable {s n k : ℕ}

/-- Index a nonempty product of certified generators. -/
structure Product (n : ℕ) where
  first : Fin n
  rest : List (Fin n)

def Product.spec (atoms : Fin n → Spec s) (p : Product n) : Spec s :=
  p.rest.foldl (fun g i => .product g (atoms i)) (atoms p.first)

private theorem proofs_cons (axes : Fin s ↪ Fin 13) (g : Spec s) (gs : List (Spec s)) :
    proofs axes (g :: gs) ↔ g.Proof axes ∧ proofs axes gs := by
  cases g <;> first | exact Iff.rfl | exact ⟨fun h => ⟨trivial, h⟩, And.right⟩

private theorem proofs_iff (axes : Fin s ↪ Fin 13) (gs : List (Spec s)) :
    proofs axes gs ↔ ∀ g ∈ gs, g.Proof axes := by
  induction gs with
  | nil => simp [proofs]
  | cons g gs ih =>
    rw [proofs_cons, ih]
    constructor
    · rintro ⟨hg, hs⟩ _ he
      rcases List.mem_cons.mp he with rfl | he
      · exact hg
      · exact hs _ he
    · intro h
      exact ⟨h _ List.mem_cons_self, fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

private theorem folded (axes : Fin s ↪ Fin 13) (atoms : Fin n → Spec s)
    (h : ∀ i, (atoms i).compatible axes = true ∧ (atoms i).Proof axes)
    (l : List (Fin n)) (g : Spec s) (hg : g.compatible axes = true ∧ g.Proof axes) :
    let product := l.foldl (fun a i => .product a (atoms i)) g
    product.compatible axes = true ∧ product.Proof axes := by
  induction l generalizing g with
  | nil => exact hg
  | cons i l ih =>
    apply ih
    exact ⟨by simp [Spec.compatible, hg.1, (h i).1], hg.2, (h i).2⟩

def check (axes : Fin s ↪ Fin 13) (atoms : Fin n → Spec s) (products : Fin k → Product n)
    (c : Certificate s k) : Bool :=
  decide (∀ i, (atoms i).compatible axes = true) &&
    CompactChamberTable.check (fun i => ((products i).spec atoms).expression)
      (fun i => ((products i).spec atoms).strict) c

theorem section_pos (axes : Fin s ↪ Fin 13) (atoms : Fin n → Spec s) (products : Fin k → Product n)
    (c : Certificate s k) (hc : check axes atoms products c = true)
    (hp : proofs axes (List.ofFn atoms)) : SectionFactorBudget.PositiveOnBudget axes c.sectionTable := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  have h (i : Fin n) : (atoms i).compatible axes = true ∧ (atoms i).Proof axes :=
    ⟨hc.1 i, (proofs_iff axes _).mp hp _ (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩
  let gs (i : Fin k) := (products i).spec atoms
  have hg (i : Fin k) : (gs i).compatible axes = true ∧ (gs i).Proof axes :=
    folded axes atoms h (products i).rest _ (h (products i).first)
  apply CheckedGenerator.section_pos axes gs c
  · simp only [CheckedGenerator.check, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun i => (hg i).1, hc.2⟩
  · apply (proofs_iff axes _).mpr
    intro g hg'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg'
    exact (hg i).2

end OMA.MDO4.CompactGeneratorProducts
