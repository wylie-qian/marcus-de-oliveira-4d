import MDO4.BlockGapCoordinates
import MDO4.SpectralCubic

/-! Exact directional masses used in the transformed coefficient bound. -/
namespace OMA.MDO4.CompactSectionPolarMass

open Matrix SpectralMatching SpectralCubic
open BlockGapCoordinates (exceptionalInt ordinaryInt)
open scoped BigOperators Matrix

set_option maxHeartbeats 50000000
set_option Elab.async false

private abbrev Vec := Fin 14 → ℤ

def e : Vec := fun i => exceptionalInt (basisIndex i)

def ordinary (a : Fin 13) : Vec := fun i => ordinaryInt a (basisIndex i)

def direction (a : Fin 14) : Vec := Fin.cases e ordinary a

def heights : Fin 4 → ℤ := ![0, 1, -1, 2]

def quadraticMass (a : Fin 14) : ℕ :=
  ∑ b : Fin 14, (polar (direction a) ones (direction b)).natAbs

def cubicMass (a : Fin 14) : ℕ :=
  ∑ b : Fin 14, ∑ c : Fin 14, (polar (direction a) (direction b) (direction c)).natAbs

private def quadraticTable : Fin 14 → ℕ := ![8, 4, 4, 4, 0, 0, 0, 0, 6, 6, 6, 6, 6, 6]
private def cubicTable : Fin 14 → ℕ := ![112, 4, 4, 4, 32, 32, 32, 32, 44, 44, 44, 44, 44, 44]

private theorem polar_left {R : Type*} [CommRing R] (x y z : Fin 14 → R) :
    polar x y z = (hessian y *ᵥ x) ⬝ᵥ z := by
  unfold polar
  rw [dotProduct_mulVec, ← mulVec_transpose, hessian_transpose]

private def fastCubicMass (a : Fin 14) : ℕ :=
  ∑ b : Fin 14, let left := hessian (direction b) *ᵥ direction a
    ∑ c : Fin 14, (left ⬝ᵥ direction c).natAbs

private theorem fastCubicMass_eq (a : Fin 14) : cubicMass a = fastCubicMass a := by
  simp only [cubicMass, fastCubicMass, polar_left]

set_option maxRecDepth 26000 in
private theorem quadratic_entry (a : Fin 14) : quadraticMass a = quadraticTable a := by
  fin_cases a <;> decide +kernel

set_option maxRecDepth 26000 in
private theorem cubic_entry (a : Fin 14) : cubicMass a = cubicTable a := by
  rw [fastCubicMass_eq]
  fin_cases a <;> decide +kernel

theorem quadratic_eq : (∑ a, quadraticMass a) = 56 := by
  simp_rw [quadratic_entry]
  decide +kernel

theorem cubic_eq : (∑ a, cubicMass a) = 516 := by
  simp_rw [cubic_entry]
  decide +kernel

end OMA.MDO4.CompactSectionPolarMass
