"""Generate the common-kernel data and the timed six-axis determinant checks."""

from argparse import ArgumentParser
from math import prod
from pathlib import Path
import re

from Certificate import check
from CompactSectionBound import HERE, directions, height_basis
from IsoclinicGlobal import inverse, matrix_product, row_reduce
from SpectralOrbitTen import hessian


LAST = (0,7,8,9,10,11,12)


def form(columns, matrix):
    return matrix_product(matrix_product(columns, matrix), list(zip(*columns, strict=True)))


def reduced_pencils():
    columns = list(zip(*height_basis(), strict=True))
    cols = columns[4:] + columns[:4]
    return [form(cols, hessian(v)) for v in [[1]*14, *directions()]]


def nullbasis(matrix):
    rows, pivots = row_reduce([row[:10] for row in matrix])
    free = [i for i in range(10) if i not in pivots]
    check(len(free) == 7, "The leading common kernel must have dimension seven")
    columns = []
    for j in free:
        column = [int(i == j) for i in range(14)]
        for i, p in enumerate(pivots):
            coefficient = rows[i][j]
            check(coefficient.denominator == 1, "Nonintegral common-kernel basis")
            column[p] = -int(coefficient)
        columns.append(column)
    columns.extend([int(i == j) for i in range(14)] for j in [*pivots, 10, 11, 12, 13])
    return columns


def row_code(row):
    check(all(x == int(x) and -8 <= x < 8 for x in row), "A matrix entry does not fit four bits")
    return sum((int(x)+8) << (4*i) for i,x in enumerate(row))


def axes_in_order():
    source = (HERE/"SixSectionData.lean").read_text(encoding="utf-8")
    axis_table = source.split("private def axisOrder", 1)[1].split("private theorem", 1)[0]
    result = [tuple(map(int, row.split(","))) for row in re.findall(r"!\[([\d, ]+)\]", axis_table)]
    check(len(result) == 103 and all(len(row) == 6 for row in result), "Incomplete axis table")
    return result


def vec(values):
    return '!['+', '.join(map(str,values))+']'


def rows(matrix):
    return vec(row_code(r) for r in matrix)


def table(values):
    return '!['+',\n  '.join(values)+']'


def basis_module():
    pencils = reduced_pencils()
    transforms = []
    inverses = []
    direction_codes = []
    for axis in LAST:
        columns = nullbasis(pencils[axis+2])
        check(len(columns) == 14, "Incorrect common-kernel dimension")
        mat = [list(row) for row in zip(*columns, strict=True)]
        transforms.append(rows(mat))
        inverses.append(rows(inverse(mat)))
        direction_codes.append(table(rows(form(columns, matrix)) for matrix in pencils))
    return f"""import MDO4.CompactSectionHeight

/-! The seven last-axis common kernels for the actual six-dimensional rows. -/

namespace OMA.MDO4.CompactSectionAllBasis

open Matrix
open scoped Matrix

private abbrev Mat := Matrix (Fin 14) (Fin 14) ℤ

def axis (i : Fin 7) : Fin 13 := {vec(LAST)} i

private def decode (row : Fin 14 → ℕ) : Mat := Matrix.of fun i j =>
  (((row i >>> (4*j.val)) % 16 : ℕ) : ℤ)-8

private def transforms : Fin 7 → Fin 14 → ℕ := {table(transforms)}
private def inverses : Fin 7 → Fin 14 → ℕ := {table(inverses)}
private def codes : Fin 7 → Fin 15 → Fin 14 → ℕ := {table(direction_codes)}

private def V (a : Fin 7) : Mat := decode (transforms a)
private def W (a : Fin 7) : Mat := decode (inverses a)
private def directions (a : Fin 7) (i : Fin 15) : Mat := decode (codes a i)

set_option maxRecDepth 25000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem data_eq (a : Fin 7) (i : Fin 15) :
    directions a i = (V a)ᵀ * ReducedHeightData.matrices i * V a := by
  fin_cases a <;> fin_cases i <;> decide +kernel

private theorem data_inv (a : Fin 7) : V a*W a=1 := by
  fin_cases a <;> decide +kernel

private theorem data_band (a : Fin 7) (i j : Fin 14)
    (h : (i.val < 10 ∧ 10 ≤ j.val) ∨ (j.val < 10 ∧ 10 ≤ i.val)) : V a i j = 0 := by
  have he : ∀ x y : Fin 14, (if (x.val < 10 ∧ 10 ≤ y.val) ∨
      (y.val < 10 ∧ 10 ≤ x.val) then V a x y else 0) = 0 := by
    fin_cases a <;> decide +kernel
  simpa only [if_pos h] using he i j

private theorem data_shift (a : Fin 7) (i j : Fin 14) (h : i.val < 7 ∨ j.val < 7) :
    directions a 0 i j = 0 := by
  have he : ∀ x y : Fin 14, (if x.val < 7 ∨ y.val < 7 then directions a 0 x y else 0) = 0 := by
    fin_cases a <;> decide +kernel
  simpa only [if_pos h] using he i j

private theorem data_axis (a : Fin 7) (i j : Fin 14) (h : i.val < 7 ∨ j.val < 7) :
    directions a (axis a).succ.succ i j = 0 := by
  have he : ∀ x y : Fin 14, (if x.val < 7 ∨ y.val < 7 then
      directions a (axis a).succ.succ x y else 0) = 0 := by
    fin_cases a <;> decide +kernel
  simpa only [if_pos h] using he i j

def basis (a : Fin 7) : CompactSectionHeight.Basis (axis a) :=
  ⟨7,V a,W a,directions a,data_inv a,by decide,data_band a,data_eq a,data_shift a,data_axis a⟩

end OMA.MDO4.CompactSectionAllBasis
"""


def samples_module(start, stop, widths, basis_module, exclude=()):
    out = ["import "+basis_module+"""
import MDO4.SixSectionData

/-! Timed actual six-dimensional matching determinant checks. -/

namespace OMA.MDO4.CompactSectionAllSamples

open scoped BigOperators
open SectionPolynomial (Term)

private def point (place : Fin 6 → ℕ) (w : ℕ) (i : Fin 6) : ℤ := 2^(w*place i)
private def term (place : Fin 6 → ℕ) (w : ℕ) (t : Term 6) : ℤ :=
  t.coefficient * 2^(w*∑ i, place i*t.powers i)

private def total (place : Fin 6 → ℕ) (w : ℕ) : List (Term 6) → ℤ → ℤ
  | [], a => a
  | t::rest, a =>
    match a+term place w t with
    | .ofNat n => total place w rest (.ofNat n)
    | .negSucc n => total place w rest (.negSucc n)

private theorem term_eq (place : Fin 6 → ℕ) (w : ℕ) (t : Term 6) :
    term place w t = t.coefficient * ∏ i, point place w i ^ t.powers i := by
  simp only [term,point,← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum,Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun i _ => (Nat.mul_assoc _ _ _).symm

private theorem total_eq (place : Fin 6 → ℕ) (w : ℕ) (l : List (Term 6)) (a : ℤ) :
    total place w l a = a + SectionPolynomial.value (point place w) l := by
  induction l generalizing a with
  | nil => simp [total,SectionPolynomial.value]
  | cons t l ih =>
    rw [total,term_eq]
    generalize hu : a+t.coefficient*(∏ i, point place w i ^ t.powers i) = u
    cases u <;> simp only [] <;> rw [ih,← hu] <;>
      simp only [SectionPolynomial.value,Int.cast_id,add_assoc]

def Checked (basis : Fin 7) (axes : Fin 6 → Fin 13) (place : Fin 6 → ℕ)
    (w : ℕ) (terms : List (Term 6)) : Prop :=
  let v := point place w
  let k := (CompactSectionHeight.invariants axes v).1
  let q := total place w terms 0
  k ≠ 0 ∧ CompactSectionHeight.evaluate (CompactSectionAllBasis.basis basis) axes v =
    -(3:ℤ)^4*k^2*(4*q)^2

instance (basis : Fin 7) (axes : Fin 6 → Fin 13) (place : Fin 6 → ℕ) (w : ℕ)
    (terms : List (Term 6)) : Decidable (Checked basis axes place w terms) := by
  unfold Checked
  infer_instance

theorem eliminant_of_checked (basis : Fin 7) (axes : Fin 6 → Fin 13) (place : Fin 6 → ℕ)
    (w : ℕ) (terms : List (Term 6)) (ha : axes (Fin.last 5) = CompactSectionAllBasis.axis basis)
    (h : Checked basis axes place w terms) :
    let v := point place w
    SpectralEliminant.eliminant (TripleKroneckerValue.gap axes v) =
      -(432 : ℤ)*(SectionPolynomial.value v terms)^2 := by
  dsimp only [Checked] at h
  rw [CompactSectionHeight.invariants_eq,CompactSectionHeight.evaluate_eq_det _ _ _ ha,
    total_eq,zero_add,← ExactDeterminant.evaluateFast_eq_det] at h
  exact ReducedHeightValue.eliminant_eq_of_reduced _ _ _ h.1 h.2

set_option maxRecDepth 96000
set_option maxHeartbeats 0
set_option Elab.async false
set_option trace.profiler true
set_option profiler.threshold 100
"""]
    for j,axes in enumerate(axes_in_order()):
        if not start<=j<stop or j in exclude:
            continue
        d=[7 if 3<=a<=6 else 5 for a in axes]
        places=[prod(d[:i]) for i in range(6)]
        out.append(f"private def axes{j} : Fin 6 → Fin 13 := {vec(axes)}\n")
        for w in widths:
            out.append(f"theorem row{j}_{w} : Checked {LAST.index(axes[-1])} axes{j} {vec(places)} "
                       f"{w} (SixSectionData.terms {j}) := by decide +kernel\n")
    out.append("end OMA.MDO4.CompactSectionAllSamples\n")
    return "\n".join(out)


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('destination',type=Path)
    parser.add_argument('--start',type=int,default=0)
    parser.add_argument('--stop',type=int,default=103)
    parser.add_argument('--exclude',type=int,action='append',default=[],
                        help='omit this zero-based row, for example one covered analytically')
    parser.add_argument('--width',type=int,action='append')
    parser.add_argument('--sample-name',default='CompactSectionAllSamples')
    parser.add_argument('--basis-module',default='CompactSectionAllBasis')
    a=parser.parse_args()
    a.destination.mkdir(parents=True, exist_ok=True)
    (a.destination/'CompactSectionAllBasis.lean').write_text(basis_module(),encoding='utf-8')
    (a.destination/(a.sample_name+'.lean')).write_text(
        samples_module(a.start,a.stop,a.width or [38,40],a.basis_module,frozenset(a.exclude)),
        encoding='utf-8')
