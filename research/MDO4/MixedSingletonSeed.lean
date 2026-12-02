import MDO4.HessianDiagonalCertificate
import MDO4.MixedSingletonPolynomial

/-! Exact two-sided inertia seeds for the mixed singleton and five-cycle section. -/

namespace OMA.MDO4.MixedSingletonSeed

open scoped Matrix BigOperators
open Matrix QuadraticForm SpectralMatching SpectralCubic
open MixedSingletonPolynomial (gap axes reference)
open BlockGapCoordinates (exceptionalInt ordinaryInt)

private abbrev Mat := Matrix (Fin 14) (Fin 14) ℤ
private abbrev Vec (R : Type*) := Fin 14 → R


private def congruenceBasis : Fin 2 → Matrix (Fin 14) (Fin 14) ℤ :=
  ![![![1,307,1789,19242,-1073144,105874072,1886102845193,-18697103647,-180645026994,3063606619914,-346512243926055,5254524925462893,1499271709597,8661407083],
    ![0,667,2149,28385,27844235,9828191465,6555403707155,-83338757221,-94774703670,50095554007374,-2213753124736053,-41165346371265297,-2328479710693,-14213790677],
    ![0,0,0,0,0,0,1815484839169,-18001254563,-113829817418,128686005976354,116591913554363,51672345376907563,-2328479710693,-14213790677],
    ![0,0,0,5194,13113481,4782017587,3189605730529,-34887574403,9797366902,119603265041314,-2209453988057119,2308593497889229,-235648123179,-1220630677],
    ![0,0,0,0,15594601,4939143187,3294408505729,-45032988575,-111119035752,90395335584252,-589535917013043,8123855688118017,5563960049063,33649328923],
    ![0,0,2160,23694,1255782,1382378754,922046628918,-1043773626,-100222814364,-37256150894064,145687452214446,-44597364023016432,-1786615103788,-10940154677],
    ![0,0,0,0,0,1375439040,917417839680,0,0,31168889528436,-392515895166912,54269789311815858,-7802807770158,-46734042677],
    ![0,0,0,0,0,0,0,3822574332,73480216414,56637226603738,737018808956174,-324698716800392,-7885390220748,-47669710277],
    ![0,0,0,0,0,0,0,0,208579182139,22322515816735,-386227969884833,1800714788084501,-15672680415996,-93736465477],
    ![0,0,0,0,0,0,0,0,0,111174595269876,-1400043326611392,91942439658730542,963707468928,5625724123],
    ![0,0,0,0,0,0,0,0,0,0,1097660292307482,6352033787177730,874075479330,5167094923],
    ![0,0,0,0,0,0,0,0,0,0,0,101629482645981636,2077314012604,12325872523],
    ![0,0,0,0,0,0,0,0,0,0,0,0,8655388005610,51766949083],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,670447723]],
   ![![1,253,325,3258,-461384,72356824,235043289357,-5944147389,-161070887250,-4197686859270,273674631255975,-4920481405072863,-1146330217641,-58315243],
    ![0,613,253,3571,5022507,1470937143,901684468659,-70326444003,-73989667638,46242108339246,-1251667880471175,-41834066374389657,-2961936020051,1206997],
    ![0,0,0,0,0,0,190688556245,-5093825665,-102544113962,119130200968114,436484250008345,33142060388639531,-2961936020051,1206997],
    ![0,0,0,1070,2699645,796063505,487986928565,-29773094305,15094098838,97382774276914,-1446808623379441,-1413771526960159,585981982703,25726997],
    ![0,0,0,0,2865245,599597105,367553025365,-35101229005,-115391144520,90755135164980,-276540758189613,-5647084079837547,5807996816225,-22577403],
    ![0,0,432,4542,485994,547955346,335896627098,-1275482586,-87790159932,-37348862327736,350198996825166,-39606120285766428,-3416194266456,3658997],
    ![0,0,0,0,0,565473600,346635316800,0,0,23020533331740,-263051038939584,31028836576203018,-7154075226626,140970997],
    ![0,0,0,0,0,0,0,7221569100,66623982238,49046290469914,569374324255334,540177626446628,-5365127999480,18125797],
    ![0,0,0,0,0,0,0,0,171927669253,6102071642149,-454976639549579,-194685289426811,-9764597297572,228016997],
    ![0,0,0,0,0,0,0,0,0,106102157386140,-1212408171954624,75544407245807790,1661593491836,-54943803],
    ![0,0,0,0,0,0,0,0,0,0,912600065366346,-5138519897330682,45735882186,-16937803],
    ![0,0,0,0,0,0,0,0,0,0,0,67468200432481308,793312074220,-44400203],
    ![0,0,0,0,0,0,0,0,0,0,0,0,7686705634922,-162525243],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,155192597]]]

private def signedDiagonal : Fin 2 → Fin 14 → ℤ :=
  ![![-1334,172886400,673142400,-80998357594,21449423028623040,-2497088724321163757760,1110927305474518223026088640,-191354262680182621475520,-16687524670003051800140160,-9762555099287847669325120978560,4462185905129854871253977496022080,1167144994164655402521312249756446400,387175171212451327640721600,-14244616292331972096000],
   ![-1226,158889600,27734400,-3065812150,1620220405032000,-107829344378662632000,40518924907825678564008000,-297981010490996371752000,-14284029981426972079363200,-7746306861288135603910627555200,2462859364993287005908912690422720,-570489760414498782401744823255119040,-21408997809976184850832716480,-7701207907244544000]]


/-- The positive and negative singleton displacements at the reference. -/
def cost {R : Type*} [Field R] (j : Fin 2) : R := (![1,-1] j : R) / 2

private def integerCost (j : Fin 2) : Fin 6 → ℤ :=
  ![![120,480,480,480,480,400], ![-120,480,480,480,480,400]] j

private def integerGap (j : Fin 2) : Vec ℤ := fun i =>
  240 * exceptionalInt (basisIndex i) + ∑ k, integerCost j k * ordinaryInt (axes k) (basisIndex i)

private def integerScore (j : Fin 2) : Vec ℤ := (![(667 : ℤ),613] j) • ones - integerGap j

private def integerHessian (j : Fin 2) : Mat := hessian (integerScore j)

private def clearScore {R : Type*} [CommRing R] (g : Vec R) : Vec R :=
  cubic g • ones - (3 * quadratic g) • g

set_option maxRecDepth 50000 in
set_option maxHeartbeats 25000000 in
set_option Elab.async false in
private theorem seed_score_rat (j : Fin 2) :
    (Int.castRingHom ℚ) ∘ integerScore j = clearScore (gap (Fin.cases (cost j) reference : Fin 6 → ℚ)) := by
  fin_cases j <;> decide +kernel

private theorem map_clear {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (g : Vec R) :
    φ ∘ clearScore g = clearScore (φ ∘ g) := by
  have hc : φ (cubic g) = cubic (φ ∘ g) := SpectralEliminant.map_polar φ g g g
  have ho : φ ∘ (ones : Vec R) = (ones : Vec S) := by funext i; simp [ones]
  have hq : φ (quadratic g) = quadratic (φ ∘ g) := by
    simp only [quadratic, SpectralEliminant.map_polar, ho]
  funext i
  simp only [clearScore, Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    ones, mul_one, map_sub, map_mul, map_ofNat, hc, hq]

private theorem seed_cast (j : Fin 2) :
    (Rat.castHom ℝ) ∘ (Fin.cases (cost j) reference : Fin 6 → ℚ) =
      Fin.cases (cost j) reference := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [Function.comp_apply, Fin.cases_zero]
    fin_cases j <;> norm_num [cost]
  · simp only [Function.comp_apply, Fin.cases_succ]
    fin_cases k <;> norm_num [reference]

private theorem seed_score_real (j : Fin 2) :
    (Int.castRingHom ℝ) ∘ integerScore j = clearScore (gap (Fin.cases (cost j) reference : Fin 6 → ℝ)) := by
  have h := congrArg (fun x : Vec ℚ => (Rat.castHom ℝ) ∘ x) (seed_score_rat j)
  rw [map_clear, MixedSingletonPolynomial.map_gap, seed_cast] at h
  simpa [Function.comp_def] using h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 25000000 in
set_option Elab.async false in
private theorem congruence_check (j : Fin 2) :
    (congruenceBasis j)ᵀ * integerHessian j * congruenceBasis j = diagonal (signedDiagonal j) := by
  fin_cases j <;> decide +kernel

private theorem diagonal_check (j : Fin 2) : ∀ i, signedDiagonal j i ≠ 0 := by
  fin_cases j <;> decide +kernel

/-- The two cleared-height Hessians have negative indices seven and nine. -/
theorem index (j : Fin 2) :
    sigNeg (hessian (clearScore (gap (Fin.cases (cost j) reference : Fin 6 → ℝ)))).toQuadraticForm' =
      (![7,9] j : ℕ) := by
  rw [← seed_score_real, ← SpectralEliminant.map_hessian]
  change sigNeg ((integerHessian j).map (Int.castRingHom ℝ)).toQuadraticForm' = _
  rw [HessianDiagonalCertificate.sigNeg_of_int_congruence _ _ _ (diagonal_check j) (congruence_check j)]
  fin_cases j <;> decide +kernel

end OMA.MDO4.MixedSingletonSeed
