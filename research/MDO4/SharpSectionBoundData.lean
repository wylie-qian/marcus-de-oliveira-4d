import MDO4.ReducedHeightValue

/-! Integral data for the directional coefficient bounds. -/

namespace OMA.MDO4.SharpSectionBoundData

open scoped BigOperators Matrix
open Matrix SpectralMatching SpectralCubic SpectralHeight SpectralEliminant
open BlockGapCoordinates (exceptionalInt ordinaryInt)

private abbrev Vec := Fin 14 → ℤ

/-- The canonical exceptional direction in the matching coordinates. -/
def e : Vec := fun i => exceptionalInt (basisIndex i)

/-- One of the thirteen ordinary directions in the matching coordinates. -/
def ordinary (a : Fin 13) : Vec := fun i => ordinaryInt a (basisIndex i)

/-- The exceptional direction followed by all ordinary directions. -/
def direction (a : Fin 14) : Vec := Fin.cases e ordinary a

/-- Coefficient mass of a quadratic row in the directional expansion. -/
def quadraticMass (a : Fin 14) : ℕ :=
  ∑ b : Fin 14, (polar (direction a) ones (direction b)).natAbs

/-- Coefficient mass of a cubic slice in the directional expansion. -/
def cubicMass (a : Fin 14) : ℕ :=
  ∑ b : Fin 14, ∑ c : Fin 14, (polar (direction a) (direction b) (direction c)).natAbs

/-- Absolute affine coefficient sum of a matching Hessian entry. -/
def heightEntry (m : ℤ) (i j : Fin 14) : ℕ :=
  (hessian (m • ones - e) i j).natAbs + ∑ a : Fin 13, (hessian (ordinary a) i j).natAbs

/-- Absolute affine coefficient sum of a compressed Hessian entry. -/
def compressionEntry (i j : Fin 9) : ℕ :=
  (compression e i j).natAbs + ∑ a : Fin 13, (compression (ordinary a) i j).natAbs

/-- The four integer evaluation heights of the cubic determinant. -/
def heights : Fin 4 → ℤ := ![0, 1, -1, 2]

/-- Absolute product bounds on the four determinant sections. -/
def heightBounds : Fin 4 → ℕ :=
  ![2291405232908795904000, 2646467266035748700160, 38592664978436401397760, 26990512166834012160000]

/-- Absolute product bound on the determinant of the nine-dimensional compression. -/
def compressionBound : ℕ := 999830386114560

/-- The four finite inequalities used in the directional bound. -/
structure Bounds : Prop where
  quadratic : (∑ a, quadraticMass a) = 56
  cubic : (∑ a, cubicMass a) = 516
  height (m : Fin 4) : (∏ j : Fin 14, ∑ i : Fin 14, heightEntry (heights m) i j) ≤ heightBounds m
  compression : (∏ j : Fin 9, ∑ i : Fin 9, compressionEntry i j) ≤ compressionBound

set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
set_option Elab.async false

private def quadraticMassTable : Fin 14 → ℕ := ![8, 4, 4, 4, 0, 0, 0, 0, 6, 6, 6, 6, 6, 6]
private def cubicMassTable : Fin 14 → ℕ := ![112, 4, 4, 4, 32, 32, 32, 32, 44, 44, 44, 44, 44, 44]

private theorem polar_left {R : Type*} [CommRing R] (x y z : Fin 14 → R) :
    polar x y z = (hessian y *ᵥ x) ⬝ᵥ z := by
  unfold polar
  rw [dotProduct_mulVec, ← mulVec_transpose, hessian_transpose]

private def fastCubicMass (a : Fin 14) : ℕ :=
  ∑ b : Fin 14, let left := hessian (direction b) *ᵥ direction a
    ∑ c : Fin 14, (left ⬝ᵥ direction c).natAbs

private theorem fastCubicMass_eq (a : Fin 14) : cubicMass a = fastCubicMass a := by
  simp only [cubicMass, fastCubicMass, polar_left]

private theorem quadraticMass_entry (a : Fin 14) : quadraticMass a = quadraticMassTable a := by
  fin_cases a <;> decide +kernel

private theorem cubicMass_entry (a : Fin 14) : cubicMass a = cubicMassTable a := by
  rw [fastCubicMass_eq]
  fin_cases a <;> decide +kernel

private theorem quadraticMass_eq : (∑ a, quadraticMass a) = 56 := by
  simp_rw [quadraticMass_entry]
  decide +kernel

private theorem cubicMass_eq : (∑ a, cubicMass a) = 516 := by
  simp_rw [cubicMass_entry]
  decide +kernel

private def heightColumns : Fin 4 → Fin 14 → ℕ :=
  ![![34, 72, 36, 38, 30, 72, 106, 30, 32, 16, 38, 8, 20, 32],
    ![42, 66, 44, 36, 32, 66, 96, 32, 32, 14, 36, 10, 18, 32],
    ![48, 86, 52, 46, 38, 86, 116, 38, 32, 20, 46, 12, 24, 32],
    ![54, 78, 60, 42, 40, 78, 94, 40, 32, 18, 42, 14, 20, 32]]

private theorem heightColumn_check (m : Fin 4) (j : Fin 14) :
    (∑ i : Fin 14, heightEntry (heights m) i j) = heightColumns m j := by
  fin_cases m <;> fin_cases j <;> decide +kernel

private theorem heightBound_check (m : Fin 4) :
    (∏ j : Fin 14, ∑ i : Fin 14, heightEntry (heights m) i j) ≤ heightBounds m := by
  simp_rw [heightColumn_check]
  fin_cases m <;> decide +kernel

private def compressionColumns : Fin 9 → ℕ := ![26, 56, 32, 48, 32, 54, 42, 88, 70]

private abbrev slot (i : Fin 9) : Fin 14 := Fin.castLE (by decide : 9 ≤ 14) i

private def compressionEntryData (i j : Fin 9) : ℕ :=
  (ReducedHeightData.matrices 1 (slot i) (slot j)).natAbs +
    ∑ a : Fin 13, (ReducedHeightData.matrices a.succ.succ (slot i) (slot j)).natAbs

private theorem compressionEntry_eq (i j : Fin 9) :
    compressionEntry i j = compressionEntryData i j := by
  have he : compression e i j = ReducedHeightData.matrices 1 (slot i) (slot j) :=
    ReducedHeightValue.compression_reference i j
  have ho (a : Fin 13) :
      compression (ordinary a) i j = ReducedHeightData.matrices a.succ.succ (slot i) (slot j) :=
    ReducedHeightValue.compression_ordinary a i j
  simp only [compressionEntry, compressionEntryData, he, ho]

private theorem compressionColumn_check (j : Fin 9) :
    (∑ i : Fin 9, compressionEntry i j) = compressionColumns j := by
  simp_rw [compressionEntry_eq]
  fin_cases j <;> decide +kernel

private theorem compressionBound_check :
    (∏ j : Fin 9, ∑ i : Fin 9, compressionEntry i j) ≤ compressionBound := by
  simp_rw [compressionColumn_check]
  decide +kernel

/-- Exact Lean verification of all directional mass constants. -/
theorem checked : Bounds :=
  ⟨quadraticMass_eq, cubicMass_eq, heightBound_check, compressionBound_check⟩

end OMA.MDO4.SharpSectionBoundData
