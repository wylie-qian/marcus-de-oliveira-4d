import MDO4.HessianDiagonalCertificate
import MDO4.PureSixCycleData

/-! Exact negative-index certificates on the uniform six-cycle ray. -/

namespace OMA.MDO4.PureSixCycleSeed

open Matrix QuadraticForm SpectralMatching SpectralCubic
open PureSixCycleData (gap map_gap)
open scoped Matrix BigOperators

private abbrev Mat := Matrix (Fin 14) (Fin 14) ℤ
private abbrev Vec (R : Type*) := Fin 14 → R

private def congruenceBasis : Fin 2 → Matrix (Fin 14) (Fin 14) ℤ :=
  ![![![1,1,1,1,-1,1,0,2,-2,0,-1,1,1,0],
     ![0,2,1,-1,1,3,2,2,-1,1,-2,0,0,0],
     ![0,0,0,2,-2,0,0,0,0,0,0,0,0,0],
     ![0,0,0,0,0,0,0,0,1,1,-1,1,1,1],
     ![0,0,0,0,0,2,2,0,0,0,-1,-3,2,1],
     ![0,0,0,0,0,0,0,2,-2,0,0,0,0,0],
     ![0,0,1,-1,1,1,1,1,-1,1,-1,-1,-1,0],
     ![0,0,0,0,0,0,1,1,-1,1,0,-2,-2,-1],
     ![0,0,0,0,0,0,0,0,0,2,-1,1,-4,-1],
     ![0,0,0,0,1,1,1,1,-1,1,-1,-3,2,1],
     ![0,0,0,0,0,0,0,0,0,0,1,1,1,1],
     ![0,0,0,0,0,0,0,0,0,0,0,2,2,1],
     ![0,0,0,0,0,0,0,0,0,0,0,0,5,2],
     ![0,0,0,0,0,0,0,0,0,0,0,0,0,1]],
   ![![1,73,73,-383,6672,-120096,1197523945,58520825,-730456619,-11520385391,1009392943,-1369179325,-178082933,-476536],
     ![0,134,73,-347,145241,-14795977,2973991377,133131345,-225153567,21136972869,-16791195870,-1488647808,-122129208,-430542],
     ![0,0,0,0,0,0,1173384649,55838681,-1007020559,120471091021,9402046124,-926436932,-122129208,-430542],
     ![0,0,0,36,34240,-3478928,699264528,34166784,59075709,86192480913,-23954208745,-31228625,39097969,307253],
     ![0,0,0,0,104329,-11196953,2250587553,98964561,-1190707518,94840858266,-2722755163,-1938445655,25747996,328847],
     ![0,0,61,-323,-5814,1546326,-310811526,-2326374,-682521228,-28676463372,9680213448,-1488647808,-122129208,-430542],
     ![0,0,0,0,0,1220976,-245416176,0,0,55196801352,-6526138413,6107492133,-111319875,1016256],
     ![0,0,0,0,0,0,0,4023216,414845910,70311161574,7358162978,-2729646980,-70418704,-601403],
     ![0,0,0,0,0,0,0,0,1359717363,28453826727,-16893337191,-474720795,-57700020,2306589],
     ![0,0,0,0,0,0,0,0,0,140437431288,-16604478747,6715512321,37188618,-1153941],
     ![0,0,0,0,0,0,0,0,0,0,20667652799,-347709155,631289,-64847],
     ![0,0,0,0,0,0,0,0,0,0,0,8823803106,37188618,-1153941],
     ![0,0,0,0,0,0,0,0,0,0,0,0,140552719,-1923334],
     ![0,0,0,0,0,0,0,0,0,0,0,0,0,2864739]]]

private def signedDiagonal : Fin 2 → Fin 14 → ℤ :=
  ![![-12,12,12,-12,12,-12,12,-12,12,-12,12,-60,60,-12],
   ![-2412,8975052,-803736,22535064,-764299230624,8596046971184544,-347288893682826762144,667393271336527776,-2665772784811845911664,-24433346603945136811692816,1535167922658292491316092,-52200418632357904057260,-33894812310750205380,-4486665128417100]]


/-- The two scales on the uniform ray, before and after its root at one. -/
def scale (j : Fin 2) : ℤ := ![0,2] j

private def integerGap (j : Fin 2) : Vec ℤ := gap (fun _ => scale j)

private def cubicValue (j : Fin 2) : ℤ := ![6,1206] j
private def quadraticValue (j : Fin 2) : ℤ := ![2,122] j

private def integerHessian (j : Fin 2) : Mat :=
  hessian (cubicValue j • ones - (3 * quadraticValue j) • integerGap j)

set_option maxRecDepth 46000 in
set_option maxHeartbeats 13000000 in
private theorem invariants (j : Fin 2) :
    cubic (integerGap j) = cubicValue j ∧ quadratic (integerGap j) = quadraticValue j := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 46000 in
set_option maxHeartbeats 23000000 in
set_option Elab.async false in
private theorem congruence_check (j : Fin 2) :
    (congruenceBasis j)ᵀ * integerHessian j * congruenceBasis j = diagonal (signedDiagonal j) := by
  fin_cases j <;> decide +kernel

private theorem diagonal_check (j : Fin 2) : ∀ i, signedDiagonal j i ≠ 0 := by
  fin_cases j <;> decide +kernel

private theorem map_integer_gap (j : Fin 2) :
    (Int.castRingHom ℝ) ∘ integerGap j = gap (fun _ => (scale j : ℝ)) :=
  map_gap (Int.castRingHom ℝ) (fun _ => scale j)

private theorem map_integer_hessian (j : Fin 2) :
    (integerHessian j).map (Int.castRingHom ℝ) =
      let g := gap (fun _ => (scale j : ℝ))
      hessian (cubic g • ones - (3 * quadratic g) • g) := by
  let f := Int.castRingHom ℝ
  let g := integerGap j
  have h₁ : f (cubicValue j) = cubic (f ∘ g) := by
    rw [← (invariants j).1]
    exact SpectralEliminant.map_polar f g g g
  have h₂ : f (quadraticValue j) = quadratic (f ∘ g) := by
    have ho : f ∘ (ones : Vec ℤ) = (ones : Vec ℝ) := by funext i; simp [f, ones]
    rw [← (invariants j).2, quadratic, SpectralEliminant.map_polar, ho]
    rfl
  rw [integerHessian, SpectralEliminant.map_hessian, ← map_integer_gap]
  congr 1
  funext i
  change f (cubicValue j * 1 - (3 * quadraticValue j) * g i) =
    cubic (f ∘ g) * 1 - (3 * quadratic (f ∘ g)) * f (g i)
  simp only [map_sub, map_mul, map_one, map_ofNat, h₁, h₂]

/-- The two cleared Hessians have negative indices seven and nine. -/
theorem index (j : Fin 2) :
    let g := gap (fun _ => (scale j : ℝ))
    sigNeg (hessian (cubic g • ones - (3 * quadratic g) • g)).toQuadraticForm' =
      (![7,9] j : ℕ) := by
  have he := map_integer_hessian j
  dsimp only at he ⊢
  rw [← he]
  rw [HessianDiagonalCertificate.sigNeg_of_int_congruence _ _ _ (diagonal_check j) (congruence_check j)]
  fin_cases j <;> decide +kernel

end OMA.MDO4.PureSixCycleSeed
