import MDO4.SectionPolynomial

/-! Shared coefficient subtrees for ordered sparse matching sections of degree at most three per variable. -/
namespace OMA.MDO4.SectionTree

open SectionPolynomial (Term)

structure Level where
  width : ℕ
  chunks : Array ℕ

/-- Read one of the four child pointers of a packed internal node. -/
def child (level : Level) (node digit : ℕ) : ℕ :=
  let index := 4 * (node - 1) + digit
  let chunk := level.chunks[index / 32]?.getD 0
  (chunk >>> (level.width * (index % 32))) % (2 ^ level.width)

/-- Read a signed coefficient from a leaf pointer. -/
def coefficient (node : ℕ) : ℤ :=
  if node % 2 = 0 then (node / 2 : ℕ) else -((node / 2 : ℕ) : ℤ)

/-- Decode a subtree at the supplied exponent address and prepend its terms to the tail. -/
def collect {s : ℕ} (levels : Array Level) :
    ℕ → ℕ → ℕ → List (Term s) → List (Term s)
  | 0, node, address, tail =>
    if node = 0 then tail else
      ⟨coefficient node, fun i => (address >>> (2 * (s - 1 - i.val))) % 4⟩ :: tail
  | depth + 1, node, address, tail =>
    if node = 0 then tail else
      let level := levels[depth]?.getD ⟨0, #[]⟩
      let next := fun digit rest => collect levels depth (child level node digit) (4*address+digit) rest
      next 0 (next 1 (next 2 (next 3 tail)))

/-- Each internal node lists the four coefficients in the next variable, in increasing order. -/
def terms (s : ℕ) (levels : Array Level) (root : ℕ) : List (Term s) :=
  collect levels s root 0 []

end OMA.MDO4.SectionTree
