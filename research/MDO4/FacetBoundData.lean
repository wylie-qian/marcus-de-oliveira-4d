import MDO4.Certificate

/-! The integer coefficient certificate for the facet with normal `(5, 1, -1, 2)`.
The terms and their coefficients are from the corresponding record in `facets.json`. -/

namespace OMA.MDO4.FacetBound

abbrev Perm := Equiv.Perm (Fin 4)
abbrev Linear := Perm → ℤ
abbrev Quadratic := Perm → Perm → ℤ

def mass : Linear := fun _ => 1

def single (i a : Fin 4) : Linear := fun σ => if σ i = a then 1 else 0

def pair (i j a b : Fin 4) : Linear := fun σ =>
  if ({σ i, σ j} : Finset (Fin 4)) = {a, b} then 1 else 0

def atomIndicator (σ : Perm) : Linear := fun τ => if τ = σ then 1 else 0

def rowScore (i : Fin 4) (t : Fin 4 → ℤ) : Linear := fun σ => t (σ i)

def colScore (i : Fin 4) (t : Fin 4 → ℤ) : Linear := fun σ => t (σ.symm i)

def mulLinear (p q : Linear) : Quadratic := fun σ τ => p σ * q τ

inductive Term where
  | single (i a : Fin 4)
  | pair (i j a b : Fin 4)
  | cross (i a j b : Fin 4)
  | rows (i j : Fin 4) (t : Fin 4 → ℤ)
  | cols (i j : Fin 4) (t : Fin 4 → ℤ)
  /-- The pairs of rows are `(ρ 0, ρ 1)` and `(ρ 2, ρ 3)`.
  The signed scales `m` and `n` encode the sign of the atom term. -/
  | atom (σ ρ : Perm) (m n : ℤ)

def Term.Valid : Term → Prop
  | .pair i j a b => i ≠ j ∧ a ≠ b
  | .rows i j _ | .cols i j _ => i ≠ j
  | _ => True

instance (T : Term) : Decidable T.Valid := by
  cases T <;> unfold Term.Valid <;> infer_instance

def Term.coeff : Term → Quadratic
  | .single i a => mulLinear mass (FacetBound.single i a)
  | .pair i j a b => mulLinear mass (FacetBound.pair i j a b)
  | .cross i a j b => mulLinear (FacetBound.single i a) (FacetBound.single j b)
  | .rows i j t => mulLinear (rowScore i t) (rowScore j t) -
      mulLinear mass (rowScore i t * rowScore j t)
  | .cols i j t => mulLinear (colScore i t) (colScore j t) -
      mulLinear mass (colScore i t * colScore j t)
  | .atom σ ρ m n =>
    let b (r : Fin 4) := FacetBound.single (ρ r) (σ (ρ r))
    (m ^ 2) • mulLinear (b 0) (b 1) +
      (n ^ 2) • mulLinear (b 2) (b 3) +
      (2 * m * n) • mulLinear mass (atomIndicator σ)

def terms : List (ℤ × Term) :=
  [(12, .single 0 1), (60, .single 1 3), (56, .single 2 2),
   (80, .pair 0 1 0 1), (96, .pair 0 1 1 3), (16, .pair 0 1 2 3),
   (112, .pair 0 2 1 2), (16, .pair 0 3 0 1),
   (12, .cross 0 0 2 2), (8, .cross 0 0 2 3), (4, .cross 0 0 3 1),
   (4, .cross 0 1 0 1), (16, .cross 0 1 1 0), (16, .cross 0 1 2 2),
   (24, .cross 0 1 3 0), (16, .cross 0 1 3 2), (4, .cross 0 2 2 1),
   (8, .cross 0 2 3 3), (8, .cross 0 3 3 0), (4, .cross 1 0 3 3),
   (8, .cross 1 1 2 0), (24, .cross 1 1 2 2), (8, .cross 1 1 3 2),
   (4, .cross 1 2 2 3), (4, .cross 1 2 3 0), (4, .cross 1 3 1 3),
   (16, .cross 1 3 2 0), (16, .cross 1 3 2 2), (24, .cross 1 3 3 0),
   (16, .cross 1 3 3 1), (4, .cross 2 1 3 0), (8, .cross 2 2 2 2),
   (12, .cross 2 2 3 3),
   (1, .rows 0 1 ![0, 2, 0, 0]), (4, .cols 0 1 ![0, 2, 1, 2]),
   (1, .cols 0 2 ![0, 0, 2, 0]), (4, .rows 0 2 ![0, 0, 2, 1]),
   (4, .cols 0 3 ![0, 1, -1, -1]), (4, .rows 0 3 ![0, 2, 0, 1]),
   (4, .cols 1 2 ![0, 0, 2, 1]), (4, .rows 1 2 ![0, 1, -1, 1]),
   (4, .rows 1 3 ![0, 0, 1, 2]), (1, .cols 1 3 ![0, 2, 0, 0]),
   (1, .rows 2 3 ![0, 0, 2, 0]), (4, .cols 2 3 ![0, 1, -1, 1])]

def gap : Linear := fun σ => 4 - _root_.MDO4.Certificate.height σ

def coeffSum (L : List (ℤ × Term)) : Quadratic := fun σ τ =>
  (L.map fun (c, T) => c * T.coeff σ τ).sum

theorem terms_valid : ∀ entry ∈ terms, 0 ≤ entry.1 ∧ entry.2.Valid := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem coefficient_identity : ∀ σ τ : Perm,
    16 * (gap σ + gap τ) = coeffSum terms σ τ + coeffSum terms τ σ := by
  decide

end OMA.MDO4.FacetBound
