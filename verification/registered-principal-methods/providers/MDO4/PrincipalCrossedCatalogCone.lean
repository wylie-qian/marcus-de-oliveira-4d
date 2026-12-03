import MDO4.RecursiveSectionCatalog

/-! Replay divisor and basic cost combinations without the CFF proof dependency. -/
namespace OMA.MDO4.PrincipalCrossedCatalogCone

open CheckedGenerator (Spec)
open RecursiveSectionCatalog (Combination Guard Library Rule)
open SectionFactorBudget (PositiveOnBudget)
open SectionPolynomial (Term)

variable {s k : ℕ} {lib : Library}

private def available : Guard lib s → Bool
  | .cff .. => false
  | .product a b => available a && available b
  | _ => true

private theorem guard_proof (axes : Fin s ↪ Fin 13) (g : Guard lib s)
    (h : g.check axes = true) (ha : available g = true) : g.spec.Proof axes := by
  induction g with
  | basic spec =>
    cases spec <;> first | exact True.intro | (have he : false = true := h; cases he)
  | face r f i => exact (lib _).positive i
  | cff t r f => cases (show false = true from ha)
  | product a b ihA ihB =>
    change (a.check axes && b.check axes) = true at h
    change (available a && available b) = true at ha
    simp only [Bool.and_eq_true] at h ha
    exact ⟨ihA h.1 ha.1, ihB h.2 ha.2⟩

private def combinationAvailable (c : Combination lib s k) : Bool :=
  decide (∀ i, available (c.guards i) = true)

def supported : Rule lib s → Bool
  | .elementary _ => true
  | .direct c | .factored _ c => combinationAvailable c

private theorem all_proofs (axes : Fin s ↪ Fin 13) (gs : List (Spec s))
    (h : ∀ g ∈ gs, g.Proof axes) : CheckedGenerator.proofs axes gs := by
  induction gs with
  | nil => exact True.intro
  | cons g gs ih =>
    have rest := ih (fun b hb => h b (List.mem_cons_of_mem g hb))
    unfold CheckedGenerator.proofs
    split
    · exact ⟨h g List.mem_cons_self, rest⟩
    · exact rest

private theorem direct (axes : Fin s ↪ Fin 13) (q : List (Term s)) (c : Combination lib s k)
    (hc : c.packedCheck axes q = true) (ha : combinationAvailable c = true) : PositiveOnBudget axes q := by
  let g := fun i => (c.guards i).spec
  have he : c.packedCheck axes q =
      (c.check axes && CheckedGenerator.check axes g (c.certificate q)) := by
    simp only [Combination.packedCheck, RecursiveRadixValue.check_eq, CheckedGenerator.check,
      CompactChamberTable.check, CompactChamberTable.checkExpression, Bool.and_assoc]
    rfl
  rw [he, Bool.and_eq_true] at hc
  have hguards : ∀ i, (c.guards i).check axes = true := of_decide_eq_true hc.1
  have havail : ∀ i, available (c.guards i) = true := of_decide_eq_true ha
  refine CheckedGenerator.section_pos axes g (c.certificate q) hc.2 (all_proofs axes _ ?_)
  intro b hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
  exact guard_proof axes (c.guards i) (hguards i) (havail i)

theorem positive (axes : Fin s ↪ Fin 13) (q : List (Term s)) (r : Rule lib s)
    (h : r.check axes q = true) (ha : supported r = true) : PositiveOnBudget axes q := by
  cases r with
  | elementary e => exact e.positive axes q h
  | direct c => exact direct axes q c h ha
  | factored p c =>
    change (c.check axes && RecursiveSectionProgram.check axes q p c.tail) = true at h
    rw [Bool.and_eq_true] at h
    have hguards : ∀ i, (c.guards i).check axes = true := of_decide_eq_true h.1
    have havail : ∀ i, available (c.guards i) = true := of_decide_eq_true ha
    exact RecursiveSectionProgram.positive axes q p c.tail h.2
      fun i => guard_proof axes (c.guards i) (hguards i) (havail i)

end OMA.MDO4.PrincipalCrossedCatalogCone
