import MDO4.GaleSectionValue

/-! Balanced radix decoding with forced intermediate integers and bit-addressed exponents. -/
namespace OMA.MDO4.GaleFastSectionDecode

open SectionPolynomial (Term)

private def force {α : Type*} (q : ℤ) (thenRead : ℤ → α) : α :=
  match q with
  | .ofNat n => thenRead (.ofNat n)
  | .negSucc n => thenRead (.negSucc n)

private theorem force_eq {α : Type*} (q : ℤ) (thenRead : ℤ → α) :
    force q thenRead = thenRead q := by cases q <;> rfl

private theorem exponents_eq (s address : ℕ) :
    (fun i : Fin s => (address >>> (2*(s-1-i.val))) % 4) = GaleSectionValue.exponents s address := by
  funext i
  unfold GaleSectionValue.exponents
  rw [Nat.shiftRight_eq_div_pow, pow_mul]
  norm_num

private def read {s : ℕ} : ℕ → ℕ → ℤ → List (Term s) → List (Term s)
  | 0, _, _, out => out.reverse
  | fuel+1, address, q, out =>
    if q=0 then out.reverse else
      let coefficient := (q+128)%256-128
      let next := (q+128)/256
      force next fun r => read fuel (address+1) r
        (if coefficient=0 then out else ⟨coefficient,fun i => (address >>> (2*(s-1-i.val))) % 4⟩::out)

private theorem read_eq {s : ℕ} (fuel address : ℕ) (q : ℤ) (out : List (Term s)) :
    read fuel address q out = GaleSectionValue.digits fuel address q out := by
  induction fuel generalizing address q out with
  | zero => rfl
  | succ fuel ih =>
    rw [read, GaleSectionValue.digits]
    split
    · rfl
    · have hr : (q+128)/256 = (q-((q+128)%256-128))/256 := by omega
      simp only [force_eq, ih, hr, exponents_eq]

/-- Decode balanced digits in increasing address order. -/
def fromRadix (s : ℕ) (q : ℤ) : List (Term s) := force q fun r => read (4^s) 0 r []

/-- Decode the same ordered terms as the geometric evaluator. -/
def table {s : ℕ} (axes : Fin s → Fin 13) : List (Term s) :=
  fromRadix s (GaleSectionValue.signedValue axes (GaleSectionValue.point s))

theorem table_eq {s : ℕ} (axes : Fin s → Fin 13) : table axes = GaleSectionValue.table axes := by
  rw [table, fromRadix, force_eq, read_eq]
  rfl

end OMA.MDO4.GaleFastSectionDecode
