import MDO4.GaleAxisDegree
import MDO4.SectionExpression

/-! The 35 mixed rectangle slopes along each ordinary block have four independent coordinates.
The fourth coefficient vanishes on ten axes and equals a negative determinant square on three. -/
namespace OMA.MDO4.GaleAxisLeading

open scoped BigOperators Matrix
open EliminantAxisDegree (direction)
open GaleCubicHeight (fourthCoefficient heightCoefficient heightCoefficient_four)
open GaleIndexedQuartic (cells rectangleValues termIndices termSign)
open GaleMatchingCoordinates (extend linear)
open SectionExpression (Expr)

/-- The first independent four rectangle slopes, in the indexed cut order. -/
def pivot : Fin 13 → Fin 4 → Fin 35 :=
  ![![0,1,17,20], ![0,1,6,9], ![0,2,5,9], ![2,3,6,7], ![1,3,5,7],
    ![1,2,15,16], ![5,6,15,16], ![0,1,16,19], ![0,2,15,19], ![0,1,6,9],
    ![0,2,5,9], ![0,3,5,10], ![0,1,7,10]]

private def ternary (p i : ℕ) : ℤ :=
  let d := (p >>> (2*i)) % 4
  if d = 1 then 1 else if d = 2 then -1 else 0

private def rowCodes : Fin 13 → ℕ := ![
  0x121000484069600000696048400012100000000000000001000004060000060401,
  0x21001084004069009000000000010000040009690090840040210010000009000401,
  0x5040000000001000050400000554410000011554400005040110000100005040001,
  0x6040100000060401069481200000000694812604010000604010000,
  0x210084a51000004050000100000405000000000000a584000021504000100504000100,
  0x1144009900100040009099004400110090004010000100040009000000000900040100,
  0x1248690069480012000000001000406000604010000001000406000604010000000000,
  0x11002044008099006066009088004022001000000000000200000800060009000401,
  0x120020004800a58000505a0084a0004000210010000200000000080005000a00040001,
  0x21200084800000969000000002000008000009696000004840001210000600000401,
  0x2200002088aa000080a000000200000000080a00554400005040110000100005040001,
  0x60400000000000100604066440000001011006644604000000011100604000001,
  0x604000001000000000000606640440010110000006660444000111000000000060401]

/-- The signed integer coefficients that reconstruct all 35 slopes. -/
def reconstruction (a : Fin 13) (j : Fin 35) (k : Fin 4) : ℤ :=
  ternary (rowCodes a) (4*j.val+k.val)

/-- Value of the selected matching on the ordinary ray. -/
def scale (a : Fin 13) : ℤ := if a = 1 ∨ a = 11 ∨ a = 12 then -1 else 0

variable {R : Type*} [CommRing R]

/-- The four-coordinate model for the mixed rectangle slopes. -/
def model (a : Fin 13) (u : Fin 4 → R) (j : Fin 35) : R :=
  ∑ k, (reconstruction a j k : R) * u k

def area (u : Fin 4 → R) : R := u 0*u 3-u 1*u 2

private def constant (c : ℤ) : Expr 4 := .table [⟨c, fun _ => 0⟩]
private def sub (p q : Expr 4) : Expr 4 := .add p (.neg q)
private def square (p : Expr 4) : Expr 4 := .mul p p
private def coordinate (i : Fin 4) : Expr 4 := .table [⟨1, fun j => if i=j then 1 else 0⟩]

private def modelExpr (a : Fin 13) (j : Fin 35) : Expr 4 := .table [
  ⟨reconstruction a j 0, ![1,0,0,0]⟩, ⟨reconstruction a j 1, ![0,1,0,0]⟩,
  ⟨reconstruction a j 2, ![0,0,1,0]⟩, ⟨reconstruction a j 3, ![0,0,0,1]⟩]

private theorem value_modelExpr (a : Fin 13) (j : Fin 35) (u : Fin 4 → R) :
    (modelExpr a j).value u = model a u j := by
  simp [modelExpr, Expr.value, SectionPolynomial.value, model, Fin.sum_univ_four,
    Fin.prod_univ_four, add_assoc]

private theorem value_coordinate (i : Fin 4) (u : Fin 4 → R) : (coordinate i).value u = u i := by
  fin_cases i <;> simp [coordinate, Expr.value, SectionPolynomial.value]

private def fourthTerm (a : Fin 13) (r : Fin 48) : Expr 4 :=
  let v := modelExpr a ∘ termIndices r
  let x := Expr.mul (v 0) (v 1)
  let y := Expr.mul (v 2) (v 3)
  let z := Expr.mul (v 4) (v 5)
  .mul (constant (termSign r))
    (sub (square (sub (sub x y) z)) (.mul (constant 4) (.mul y z)))

private def fourthExpr (a : Fin 13) : Expr 4 :=
  (List.ofFn (fourthTerm a)).foldr Expr.add (constant 0)

private theorem value_fourthExpr (a : Fin 13) (u : Fin 4 → R) :
    (fourthExpr a).value u = fourthCoefficient (model a u) := by
  have go (l : List (Expr 4)) : (l.foldr Expr.add (constant 0)).value u =
      (l.map fun e => e.value u).sum := by
    induction l with
    | nil => simp [constant, Expr.value, SectionPolynomial.value]
    | cons e rest ih => simp [Expr.value, ih]
  rw [fourthExpr, go, List.map_ofFn, List.sum_ofFn, fourthCoefficient]
  apply Finset.sum_congr rfl
  intro r _
  simp [fourthTerm, sub, square, constant, Expr.value, SectionPolynomial.value,
    value_modelExpr, Function.comp_apply, pow_two, sub_eq_add_neg, mul_assoc]

private def squareExpr (a : Fin 13) : Expr 4 :=
  .mul (constant (12*scale a))
    (square (sub (.mul (coordinate 0) (coordinate 3)) (.mul (coordinate 1) (coordinate 2))))

private theorem value_squareExpr (a : Fin 13) (u : Fin 4 → R) :
    (squareExpr a).value u = 12 * (scale a : R) * (area u)^2 := by
  simp [squareExpr, square, sub, constant, Expr.value, SectionPolynomial.value,
    value_coordinate, area, pow_two, sub_eq_add_neg]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem square_check (a : Fin 13) :
    SectionExpression.check 4 (fourthExpr a) (squareExpr a) = true := by
  fin_cases a <;> decide +kernel

/-- The fourth coefficient in the four selected slope coordinates. -/
theorem fourth_from_model (a : Fin 13) (u : Fin 4 → R) :
    fourthCoefficient (model a u) = 12 * (scale a : R) * (area u)^2 := by
  rw [← value_fourthExpr, ← value_squareExpr]
  exact SectionExpression.value_eq_of_check 4 _ _ (square_check a) u

/-- The fourth coefficient is nonpositive for every real choice of slope coordinates. -/
theorem fourth_model_nonpos (a : Fin 13) (u : Fin 4 → ℝ) : fourthCoefficient (model a u) ≤ 0 := by
  rw [fourth_from_model]
  have ha : (scale a : ℝ) ≤ 0 := by
    unfold scale
    split <;> norm_num
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ha) (sq_nonneg _)

private def scoreCodes : Fin 13 → ℕ := ![
  0x14514000514500014514000514500000000,
  0x145000a00000000480140492005012000000000500861,
  0x12480a00000000000000000005145000000000012480140492005,
  0x514500014514000514500014514000,
  0x500861014021840000000000514500000000000000012480a00,
  0x492005000000012005012480140480000000140492000000000,
  0x5145000145140005145000145140000000000000000,
  0x514500000000014021840500861014021840000000,
  0x50086100000001400028a00000002100a021840280840000000,
  0x514002800000000000000001248014049200500000001400028a,
  0x48014049200501200000002800014500000000086100a,
  0x12480a00492028000000000145000a05140028,
  0x145140005145000000000000000000000000000a28a00028a28]

private def axisScore (a : Fin 13) (m : Fin 105) : ℤ := ternary (scoreCodes a) m.val

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem axisScore_int (a : Fin 13) :
    ∀ m, extend (direction a : Fin 14 → ℤ) m = axisScore a m := by
  fin_cases a <;> decide +kernel

private theorem extend_direction (a : Fin 13) (m : Fin 105) :
    extend (direction a : Fin 14 → R) m = (axisScore a m : R) := by
  rw [← axisScore_int a m]
  simp [extend, direction, Int.cast_sum, Int.cast_mul]

/-- The selected matching has integral coefficient zero or minus one on each ordinary ray. -/
theorem extend_direction_selected (a : Fin 13) :
    extend (direction a : Fin 14 → R) 2 = (scale a : R) := by
  have h : ∀ a, axisScore a 2 = scale a := by decide +kernel
  rw [extend_direction, h]

/-- The integral coefficient matrix of the polarized rectangle values on the ray. -/
def slopeCoefficient (a : Fin 13) (j : Fin 35) (i : Fin 14) : ℤ :=
  let c := cells j
  axisScore a (c 1)*linear (c 2) i + axisScore a (c 2)*linear (c 1) i -
    axisScore a (c 0)*linear (c 3) i - axisScore a (c 3)*linear (c 0) i

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
/-- Every row of the mixed slope matrix is the indicated combination of the four pivot rows. -/
theorem slopeCoefficient_factor (a : Fin 13) :
    ∀ j i, slopeCoefficient a j i =
      ∑ k, reconstruction a j k * slopeCoefficient a (pivot a k) i := by
  fin_cases a <;> decide +kernel

def slopeMatrix (a : Fin 13) : Matrix (Fin 35) (Fin 14) ℤ := Matrix.of (slopeCoefficient a)

def reconstructionMatrix (a : Fin 13) : Matrix (Fin 35) (Fin 4) ℤ := Matrix.of (reconstruction a)

def pivotMatrix (a : Fin 13) : Matrix (Fin 4) (Fin 14) ℤ :=
  Matrix.of (fun k => slopeCoefficient a (pivot a k))

theorem slopeMatrix_factor (a : Fin 13) :
    slopeMatrix a = reconstructionMatrix a * pivotMatrix a := by
  ext j i
  exact slopeCoefficient_factor a j i

private def columns : Fin 13 → Fin 4 → Fin 14 :=
  ![![0,2,3,12], ![0,6,8,13], ![6,9,11,12], ![0,5,7,10], ![0,5,7,10],
    ![0,1,3,4], ![0,1,3,4], ![1,2,5,9], ![2,3,10,11], ![0,5,6,10],
    ![0,1,3,4], ![0,1,10,13], ![0,3,5,8]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
/-- The four pivot slopes have a unit determinant on a four-column coordinate restriction. -/
theorem pivot_minor (a : Fin 13) :
    Int.natAbs (Matrix.det (fun j i => slopeCoefficient a (pivot a j) (columns a i) :
      Matrix (Fin 4) (Fin 4) ℤ)) = 1 := by
  fin_cases a <;> decide +kernel

private theorem extend_add (g e : Fin 14 → R) (m : Fin 105) :
    extend (g+e) m = extend g m + extend e m := by
  simp [extend, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Polarization is the slope of the affine rectangle on a null direction. -/
def mixedSlope (a : Fin 13) (g : Fin 14 → R) (j : Fin 35) : R :=
  rectangleValues (g + direction a) j - rectangleValues g j - rectangleValues (direction a) j

theorem mixedSlope_eq_sum (a : Fin 13) (g : Fin 14 → R) (j : Fin 35) :
    mixedSlope a g j = ∑ i, (slopeCoefficient a j i : R) * g i := by
  let c := cells j
  calc
    _ = (axisScore a (c 1) : R)*extend g (c 2) + (axisScore a (c 2) : R)*extend g (c 1) -
      (axisScore a (c 0) : R)*extend g (c 3) - (axisScore a (c 3) : R)*extend g (c 0) := by
        simp only [mixedSlope, rectangleValues, extend_add, extend_direction, c]
        ring
    _ = _ := by
      simp only [extend, slopeCoefficient, Int.cast_add, Int.cast_sub, Int.cast_mul, c,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- The four selected mixed rectangle slopes of an arbitrary score. -/
def selectedSlopes (a : Fin 13) (g : Fin 14 → R) (k : Fin 4) : R :=
  mixedSlope a g (pivot a k)

theorem mixedSlope_eq_model (a : Fin 13) (g : Fin 14 → R) :
    mixedSlope a g = model a (selectedSlopes a g) := by
  funext j
  simp only [model, selectedSlopes, mixedSlope_eq_sum]
  simp_rw [slopeCoefficient_factor a j, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc,
    Finset.mul_sum]
  exact Finset.sum_comm

/-- The quartic of the ordinary mixed slope has the asserted exact square. -/
theorem fourth_from_mixedSlope (a : Fin 13) (g : Fin 14 → R) :
    fourthCoefficient (mixedSlope a g) =
      12 * extend (direction a : Fin 14 → R) 2 * (area (selectedSlopes a g))^2 := by
  rw [mixedSlope_eq_model, fourth_from_model, extend_direction_selected]

theorem fourth_mixedSlope_nonpos (a : Fin 13) (g : Fin 14 → ℝ) :
    fourthCoefficient (mixedSlope a g) ≤ 0 := by
  rw [mixedSlope_eq_model]
  exact fourth_model_nonpos _ _

theorem fourth_mixedSlope_zero (a : Fin 13) (g : Fin 14 → R)
    (h : ¬(a = 1 ∨ a = 11 ∨ a = 12)) : fourthCoefficient (mixedSlope a g) = 0 := by
  rw [fourth_from_mixedSlope, extend_direction_selected]
  simp [scale,h]

private theorem ordinary_increment_eq_mixedSlope (a : Fin 13) (g : Fin 14 → R) :
    (fun j => rectangleValues (g+direction a) j - rectangleValues g j) = mixedSlope a g := by
  funext j
  simp [mixedSlope, GaleAxisDegree.ordinary_rectangles]

/-- The actual fourth height coefficient along each ordinary direction. -/
theorem heightCoefficient_ordinary (a : Fin 13) (g : Fin 14 → R) :
    heightCoefficient (rectangleValues g) (fun j => rectangleValues (g+direction a) j -
      rectangleValues g j) 4 =
      12 * extend (direction a : Fin 14 → R) 2 * (area (selectedSlopes a g))^2 := by
  rw [ordinary_increment_eq_mixedSlope, heightCoefficient_four, fourth_from_mixedSlope]

theorem heightCoefficient_ordinary_nonpos (a : Fin 13) (g : Fin 14 → ℝ) :
    heightCoefficient (rectangleValues g) (fun j => rectangleValues (g+direction a) j -
      rectangleValues g j) 4 ≤ 0 := by
  rw [ordinary_increment_eq_mixedSlope, heightCoefficient_four]
  exact fourth_mixedSlope_nonpos a g

theorem heightCoefficient_ordinary_zero (a : Fin 13) (g : Fin 14 → R)
    (h : ¬(a = 1 ∨ a = 11 ∨ a = 12)) :
    heightCoefficient (rectangleValues g) (fun j => rectangleValues (g+direction a) j -
      rectangleValues g j) 4 = 0 := by
  rw [ordinary_increment_eq_mixedSlope, heightCoefficient_four]
  exact fourth_mixedSlope_zero a g h

end OMA.MDO4.GaleAxisLeading
