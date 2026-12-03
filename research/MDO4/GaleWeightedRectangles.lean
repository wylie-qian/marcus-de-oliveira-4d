import MDO4.GaleFourierPencil
import MDO4.GaleFourierQuadratic

/-! The signed sum of rectangle constants is a multiple of the matching quadratic. -/
namespace OMA.MDO4.GaleFourierChart

open scoped BigOperators Matrix
open GaleIndexedQuartic (cells rectangleValues)
open GaleMatchingCoordinates (linear extend)
open GaleCubicHeight (addConst)

private def extensionCodes : Fin 105 → ℕ := ![
  0x124924ca48b, 0x126524922d2, 0x1265245a2d9, 0xa4d24cb44b, 0xa4924d348a, 0x1245249a4d1, 0xa4d2493452, 0xa492493492,
  0x124524924d2, 0xa2d24d364a, 0xa2d24cb64b, 0x1249248a493, 0x122924d268a, 0x12292492692, 0x1249245249a, 0x1249a2914d2,
  0x13452299319, 0x1344a49a2d9, 0xa4d24ca492, 0xa4924d2492, 0x1245249a492, 0xa4ca6cb452, 0xa48a4d3492, 0x1245229a4d2,
  0x94d26cb60b, 0x94d24cb64b, 0x124922924d2, 0x1149a49264b, 0x1149249364b, 0x1248a493492, 0x1249a2594d9, 0x132922994d9,
  0x1328a4d2492, 0xa4d2492492, 0xa2d24d2492, 0x122924d2492, 0xa4ca6cb44b, 0xa2c970b64b, 0x122914d2692, 0x94d26cb44b,
  0x94d16cb64b, 0x12491492692, 0x1149a492492, 0x114916cb64b, 0x124896cb64b, 0x124924914d9, 0x1249249149a, 0x12492492453,
  0x124924914d2, 0x124924912da, 0x1249249229a, 0x1249249248b, 0x12492492493, 0x1249249249a, 0x124924922d2, 0x124924924d2,
  0x12492492692, 0x124924922d9, 0x12492493492, 0x1249249364b, 0x1248a6ca492, 0x1248a4d2492, 0x1249229a492, 0x1248a692492,
  0x124896d2492, 0x124914d2492, 0x1249245a492, 0x1249249a492, 0x124924d2492, 0x12491692492, 0x12492692492, 0x12493492492,
  0x124916ca492, 0x1249a492492, 0x1249b25a492, 0x1169268a453, 0x11692492492, 0x1249229a4d1, 0x114d268a453, 0x114d16ca64b,
  0x124914d268a, 0x122d2492492, 0x124d2492492, 0x12692492492, 0x122d16ca64b, 0x124d268a453, 0x1269345229a, 0x124916ca64b,
  0x13492492492, 0x1349325a2d9, 0x1169a452453, 0x1169249344b, 0x1248a4d348a, 0x114da48a453, 0x114d16cb60b, 0x124896d364a,
  0x122d24ca492, 0x1a492492492, 0x1a65245a492, 0x122d16ca652, 0x1a49a45149a, 0x1a65b2192da, 0x12491692652, 0x1b4524594d9,
  0x1b453259319
]

private def cellsTable : Fin 35 → Fin 4 → Fin 105 :=
![
  ![0,1,15,16],
  ![3,4,18,19],
  ![6,7,21,22],
  ![9,10,24,25],
  ![12,13,27,28],
  ![6,9,33,34],
  ![3,10,36,37],
  ![4,7,39,40],
  ![5,8,42,43],
  ![0,11,51,52],
  ![1,8,54,55],
  ![2,7,57,58],
  ![2,5,69,70],
  ![1,4,72,73],
  ![0,3,87,88],
  ![21,24,36,39],
  ![18,25,33,40],
  ![19,22,34,37],
  ![20,23,35,38],
  ![15,26,48,55],
  ![16,23,49,52],
  ![17,22,50,53],
  ![17,20,64,67],
  ![16,19,65,68],
  ![15,18,80,83],
  ![30,41,45,56],
  ![31,38,46,53],
  ![32,37,47,52],
  ![32,35,61,68],
  ![31,34,62,67],
  ![30,33,77,82],
  ![47,50,62,65],
  ![46,49,61,64],
  ![45,48,76,79],
  ![60,63,75,78]]



private theorem extensionCode_eq (i : Fin 105) (j : Fin 14) :
    linear i j = (((extensionCodes i / 2^(3*j.val)) % 8 : ℕ) : ℤ) - 2 := by
  rw [← Nat.shiftRight_eq_div_pow]
  rfl

private theorem cellsTable_eq (i : Fin 35) (j : Fin 4) :
    cells i j = cellsTable i j := by
  revert i j
  decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 20000000 in
theorem weighted_rectangles {R : Type*} [CommRing R] (g : Fin 14 → R) :
    2 * addConst (rectangleValues g) = 3 * SpectralCubic.quadratic g := by
  simp only [addConst, rectangleValues, GaleCubicHeight.weight, extend, cellsTable_eq, cellsTable,
    extensionCode_eq, extensionCodes, SpectralCubic.quadratic, SpectralCubic.polar,
    SpectralCubic.ones, SpectralMatching.hessian, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_sub,
    Fin.val_succ, Fin.val_zero, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]
  norm_num
  ring!

/-- The top height term in the actual indexed Fourier pencil is minus twenty-four
times the selected matching and the square of half the matching quadratic. -/
theorem indexedQuartic_cubic (u : Fin 13 → ℝ) (t : ℝ) :
    let g := chart u
    let v := GaleCubicHeight.slopes (u 0) (u 1) (u 2) (u 3)
    let coeff := GaleCubicHeight.heightCoefficient (rectangleValues g) v
    let ell := extend g 2
    let k := SpectralCubic.quadratic g / 2
    GaleIndexedQuartic.indexedQuartic (fun i => t-g i) =
      coeff 0+t*coeff 1+t^2*coeff 2+t^3*(-24*ell*k^2) := by
  dsimp only
  let q := GaleCubicHeight.κ (u 0) (u 1) (u 2) (u 3)
  have hk : SpectralCubic.quadratic (chart u) = 8*q := quadratic_of_chart u
  have hw := weighted_rectangles (chart u)
  rw [hk] at hw
  have hw' : addConst (rectangleValues (chart u)) = 12*q := by linarith only [hw]
  rw [indexedQuartic_of_chart, matching_of_chart, hk, hw']
  ring

end OMA.MDO4.GaleFourierChart
