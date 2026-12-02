import MDO4.CanonicalCrossedBudget
import MDO4.CFFSpin

/-! The canonical unitary bound for one singleton and two crossed pair masses. -/
namespace OMA.MDO4.CanonicalCFFBudget

open scoped BigOperators
open SpectralOrbit (Unitary4 Orthogonal4)
open BlockGapCoordinates (ordinaryCost)
open CanonicalMatrixBudget (canonicalObstruction exists_orthogonal_cff_spin_costs)

/-- The canonical CFF block inequality for a real orthogonal matrix. -/
theorem orthogonal_cff (O : Orthogonal4) :
    let w := weight (complexOrthogonal O)
    let Y := Real.sqrt (ordinaryCost w 3)
    let F := Real.sqrt (ordinaryCost w 9)
    let H := Real.sqrt (ordinaryCost w 11)
    2*canonicalObstruction w ≤ ordinaryCost w 3 + 2*Y*(F+H) + 2*F*H := by
  dsimp only
  obtain ⟨q,r,hq,hr,hτ,hY,hF,hH⟩ := exists_orthogonal_cff_spin_costs O
  rw [hτ,hY,hF,hH]
  simp only [Real.sqrt_sq_eq_abs,Fin.sum_univ_four] at hq hr ⊢
  have h := CFFSpin.bound (q 0) (q 1) (q 2) (q 3) (r 0) (r 1) (r 2) (r 3) (hq.trans hr.symm)
  dsimp only [CFFQuartic.phi] at h
  rw [sq_abs] at h
  exact h

/-- The same three-block CFF bound on actual costs of every complex unitary. -/
theorem unitary_cff (U : Unitary4) :
    let w := weight U
    let Y := Real.sqrt (ordinaryCost w 3)
    let F := Real.sqrt (ordinaryCost w 9)
    let H := Real.sqrt (ordinaryCost w 11)
    2*canonicalObstruction w ≤ ordinaryCost w 3 + 2*Y*(F+H) + 2*F*H :=
  CanonicalCrossedBudget.unitary_three_block_bound U 3 9 11 orthogonal_cff

end OMA.MDO4.CanonicalCFFBudget
