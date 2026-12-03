import MDO4.EliminantAxisDegree
import MDO4.ExactDeterminant

/-! Integral coordinates for the four singleton directions. -/
namespace OMA.MDO4.CompactSectionSingletonData

open Matrix SpectralMatching SpectralCubic EliminantAxisDegree
open scoped Matrix

private abbrev Mat := Matrix (Fin 14) (Fin 14) ℤ

def axis (b : Fin 4) : Fin 13 := ⟨b.val+3, by omega⟩

/-- The first six columns are in both kernels. The first two are the axis and the unit vector. -/
structure Certificate (a : Fin 13) where
  V : Mat
  determinant : V.det^2 = 1
  axis_column : V.col 0 = direction a
  unit_column : V.col 1 = ones
  height_kernel : ∀ i j : Fin 14, j.val < 6 → (hessian ones*V : Mat) i j = 0
  axis_kernel : ∀ i j : Fin 14, j.val < 6 → (hessian (direction a)*V : Mat) i j = 0
  height_annihilates_axis : hessian ones *ᵥ direction a = (0 : Fin 14 → ℤ)

private def decode (row : Fin 14 → ℕ) : Mat :=
  Matrix.of fun i j => (((row i >>> (4*j.val)) % 16 : ℕ) : ℤ)-8

private def data : Fin 4 → Fin 14 → ℕ := ![![38430716837005465, 38430717088663705, 38430721115195545, 38430785539704985, 38430716820228249, 38431816331794840, 38448309006211480, 38712191796939160, 38430716820228248, 38430716820228504, 42934316447602840, 38430716820232344, 38430716820293784, 38430716821276824],
  ![38430716837005465, 38430716820228249, 38430717089773464, 38430721115260824, 38430785540815000, 38431816331794840, 38448309006211480, 38712191796938904, 38430716820228248, 38430716820228504, 42934316448647320, 38430716820232344, 38430716820293784, 38430716821276824],
  ![38430716837005465, 38430717089716120, 38430721115191704, 38430785539704984, 38431816332904600, 38430716820228249, 38448309007325080, 38712191797000344, 38430716820228248, 42934316448712600, 38430716820228504, 38430716820232344, 38430716820293784, 38430716821276824],
  ![38430716837005465, 38430717088602520, 38430721115195545, 38430785539709080, 38431816331856280, 38448309006272665, 38712191796877720, 42934316447598745, 38430716820228248, 38430716820228504, 38430716820228249, 38430716820232344, 38430716820293784, 38430716821276824]]

private def V (b : Fin 4) : Mat := decode (data b)

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem det_data (b : Fin 4) : (V b).det^2 = 1 := by
  rw [← ExactDeterminant.evaluateFast_eq_det]
  fin_cases b <;> decide +kernel

private theorem axis_data (b : Fin 4) : (V b).col 0 = direction (axis b) := by
  fin_cases b <;> decide +kernel

private theorem unit_data (b : Fin 4) : (V b).col 1 = ones := by
  fin_cases b <;> decide +kernel

private theorem height_kernel_data (b : Fin 4) (i j : Fin 14) (hj : j.val < 6) :
    (hessian ones*V b : Mat) i j = 0 := by
  have h : ∀ i j : Fin 14,
      (if j.val < 6 then (hessian ones*V b : Mat) i j else 0) = 0 := by
    fin_cases b <;> decide +kernel
  simpa only [if_pos hj] using h i j

private theorem axis_kernel_data (b : Fin 4) (i j : Fin 14) (hj : j.val < 6) :
    (hessian (direction (axis b))*V b : Mat) i j = 0 := by
  have h : ∀ i j : Fin 14,
      (if j.val < 6 then (hessian (direction (axis b))*V b : Mat) i j else 0) = 0 := by
    fin_cases b <;> decide +kernel
  simpa only [if_pos hj] using h i j

private theorem axis_killed (b : Fin 4) :
    hessian ones *ᵥ direction (axis b) = (0 : Fin 14 → ℤ) := by
  fin_cases b <;> decide +kernel

def certificate (b : Fin 4) : Certificate (axis b) :=
  ⟨V b, det_data b, axis_data b, unit_data b, height_kernel_data b, axis_kernel_data b, axis_killed b⟩

theorem axis_exists (a : Fin 13) (h : ¬ (a.val < 3 ∨ 7 ≤ a.val)) :
    ∃ b : Fin 4, axis b = a := by
  refine ⟨⟨a.val-3, by omega⟩, Fin.ext ?_⟩
  change a.val-3+3 = a.val
  omega

end OMA.MDO4.CompactSectionSingletonData
