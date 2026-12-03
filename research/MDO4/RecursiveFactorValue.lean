import MDO4.SectionFactorBudget

/-! Recover exact section cofactors from one integer division and a checked product. -/
namespace OMA.MDO4.RecursiveFactorValue

open SectionPolynomial (Term value)
open SectionFactorBudget (PositiveOnBudget)

variable {s : ℕ}

private def address (radix : ℕ) (t : Term s) : ℕ :=
  (List.ofFn t.powers).foldl (fun n e => radix*n+e) 0

/-- Evaluate a table in the digit order used for the computed quotient. -/
def pack (d bits : ℕ) (l : List (Term s)) : ℤ :=
  l.foldl (fun acc t => acc + t.coefficient *
    (↑((1 : ℕ) <<< (bits * address (d+1) t)) : ℤ)) 0

private def digits (d bits : ℕ) : ℕ → ℕ → ℤ → List (Term s) → List (Term s)
  | 0, _, _, acc => acc.reverse
  | fuel+1, i, z, acc =>
    if z = 0 then acc.reverse else
      let base : ℤ := ↑((1 : ℕ) <<< bits)
      let half : ℤ := ↑((1 : ℕ) <<< (bits-1))
      let c := (z+half)%base-half
      let next := if c = 0 then acc else
        ⟨c, fun j => (i / (d+1)^(s-1-j.val)) % (d+1)⟩ :: acc
      digits d bits fuel (i+1) ((z-c)/base) next

/-- Quotient candidates can be read directly from two already computed section values. -/
def fromPacked (d bits : ℕ) (n divisor : ℤ) : List (Term s) :=
  digits d bits ((d+1)^s) 0 (n / divisor) []

/-- A balanced-radix cofactor candidate, obtained without storing its terms. -/
def candidate (d bits : ℕ) (l divisor : List (Term s)) : List (Term s) :=
  fromPacked d bits (pack d bits l) (pack d bits divisor)

/-- Compute the last factor after removing a list of proposed divisors. -/
def completed (d bits : ℕ) (l : List (Term s)) (first : List (List (Term s))) :
    List (List (Term s)) :=
  first ++ [first.foldl (candidate d bits) l]

/-- Certify the whole product independently of the search for the quotient. -/
def check (d bits : ℕ) (l : List (Term s)) (first : List (List (Term s))) : Bool :=
  SectionFactorization.check d l (completed d bits l first)

theorem value_product_of_check {R : Type*} [CommRing R] (d bits : ℕ)
    (l : List (Term s)) (first : List (List (Term s))) (h : check d bits l first = true)
    (x : Fin s → R) : value x l = ((completed d bits l first).map (value x)).prod :=
  SectionFactorization.value_product_of_check _ _ _ h x

/-- An exactly checked reconstructed cofactor needs no separate transmitted table. -/
theorem value_mul_of_check {R : Type*} [CommRing R] (d bits : ℕ)
    (l divisor : List (Term s)) (h : check d bits l [divisor] = true)
    (x : Fin s → R) : value x l = value x divisor * value x (candidate d bits l divisor) := by
  simpa only [completed, List.foldl_cons, List.foldl_nil, List.singleton_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    using value_product_of_check d bits l [divisor] h x

/-- A proper-face divisor inherits strict positivity from the whole section. -/
theorem positive_divisor (axes : Fin s ↪ Fin 13) (bits : ℕ)
    (l divisor : List (Term s)) (hl : PositiveOnBudget axes l)
    (h : check 3 bits l [divisor] = true)
    (hconstant : 0 < value (fun _ : Fin s => (0:ℤ)) divisor) :
    PositiveOnBudget axes divisor :=
  SectionFactorBudget.positive_factor axes l divisor (candidate 3 bits l divisor) hl h hconstant

/-- Positive proposed factors and a positive reconstructed residual prove the section sign. -/
theorem positive_completed (axes : Fin s ↪ Fin 13) (bits : ℕ)
    (l : List (Term s)) (first : List (List (Term s)))
    (h : check 3 bits l first = true)
    (hf : ∀ f ∈ first, PositiveOnBudget axes f)
    (hr : PositiveOnBudget axes (first.foldl (candidate 3 bits) l)) : PositiveOnBudget axes l := by
  refine SectionFactorBudget.positive_product axes l _ h ?_
  intro f hf'
  rcases List.mem_append.mp hf' with hfirst | hlast
  · exact hf f hfirst
  · exact (List.mem_singleton.mp hlast).symm ▸ hr

/-- A positive section and positive removed factors give a positive residual. -/
theorem positive_residual (axes : Fin s ↪ Fin 13) (bits : ℕ)
    (l : List (Term s)) (first : List (List (Term s)))
    (h : check 3 bits l first = true) (hl : PositiveOnBudget axes l)
    (hf : ∀ f ∈ first, PositiveOnBudget axes f) :
    PositiveOnBudget axes (first.foldl (candidate 3 bits) l) := by
  intro U x hx hc
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  have hp : 0 < (first.map (value x)).prod := by
    apply List.prod_pos
    intro v hv
    obtain ⟨f, hmem, rfl⟩ := List.mem_map.mp hv
    simpa only [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] using hf f hmem U x hx hc
  have hl' : 0 < value x l := by
    simpa only [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] using hl U x hx hc
  rw [value_product_of_check _ _ _ _ h] at hl'
  simp only [completed, List.map_append, List.map_cons, List.map_nil, List.prod_append,
    List.prod_cons, List.prod_nil, mul_one] at hl'
  exact (mul_pos_iff_of_pos_left hp).1 hl'

end OMA.MDO4.RecursiveFactorValue
