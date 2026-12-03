"""Generate integral bases of the simultaneous height and singleton kernels."""

from argparse import ArgumentParser
from pathlib import Path

from Certificate import check
from CompactSectionBound import directions
from CompactSectionFullValues import rows, table
from IsoclinicGlobal import matrix_product, row_reduce
from IsoclinicGlobalClassical import determinant
from SpectralOrbitTen import hessian


def singleton_basis(u):
    one = [1] * len(u)
    j, b = hessian(one), hessian(u)
    reduced, pivots = row_reduce(j + b)
    check(len(pivots) == 8, "The joint pencil should have an eight-dimensional image")
    free = [i for i in range(len(u)) if i not in pivots]
    first = next(i for i in free if u[i] == 1)
    second = next(i for i in free if u[i] == 0)
    columns = [u, one]
    for i in free:
        if i in (first, second):
            continue
        column = [int(k == i) for k in range(len(u))]
        for k, pivot in enumerate(pivots):
            column[pivot] = -reduced[k][i]
        columns.append(column)
    columns.extend([int(k == i) for k in range(len(u))] for i in pivots)
    kernel = list(zip(*columns[:6], strict=True))
    check(not any(x for m in (j, b) for row in matrix_product(m, kernel) for x in row),
          "A purported common kernel vector is not annihilated")
    basis = [list(row) for row in zip(*columns, strict=True)]
    check(abs(determinant(basis)) == 1, "The coordinates must be unimodular")
    return basis


HEAD = """import MDO4.EliminantAxisDegree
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

"""


TAIL = """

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
"""


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    aligned = table(rows(singleton_basis(u)) for u in directions()[4:8])
    args.destination.write_text(HEAD + "private def data : Fin 4 → Fin 14 → ℕ := " + aligned + TAIL,
                                encoding="utf-8")
