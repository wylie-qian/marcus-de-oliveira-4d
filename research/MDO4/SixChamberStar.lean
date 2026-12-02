import MDO4.FiveChamberGenerators

/-! The principal slack with two other principal coordinates. -/

namespace OMA.MDO4.SixChamberStar

open scoped BigOperators
open SectionExpression (Expr)
open FiveChamberCertificate (constant coordinate sub)
open BlockGapCoordinates (ordinaryCost expectation exceptional)
open SpectralOrbit (Unitary4)

variable {s : ℕ}

/-- The two-neighbor principal slack as a polynomial expression. -/
def star (i j k : Fin s) : Expr s :=
  sub (constant 1) (.mul (coordinate i) (.add (coordinate j) (coordinate k)))

/-- The principal product bounds make the two-neighbor slack strictly
positive under the original unitary budget. -/
theorem star_pos (U : Unitary4) (axes : Fin s ↪ Fin 13) (i j k : Fin s)
    (hi : (axes i).val < 3) (hj : (axes j).val < 3) (hk : (axes k).val < 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : Fin s → ℝ) (hx : ∀ p, 0 ≤ x p)
    (hc : (∑ p, x p * ordinaryCost (weight U) (axes p)) < -expectation (weight U) exceptional) :
    0 < (star i j k).value x := by
  have hne : i ∉ ({j,k} : Finset (Fin s)) := by simp [hij,hik]
  have hp (p : Fin s) (hp : p ∈ ({j,k} : Finset (Fin s))) : (axes p).val < 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hj
    · exact hk
  have h := PrincipalSectionPositivity.unitary_slack_pos U axes i {j,k} hi hp hne x hx hc
  simpa only [star, FiveChamberCertificate.sub_value, FiveChamberCertificate.constant_value,
    Expr.value, FiveChamberCertificate.coordinate_value, Int.cast_one, Finset.sum_pair hjk] using h

end OMA.MDO4.SixChamberStar
