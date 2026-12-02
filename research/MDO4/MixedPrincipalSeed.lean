import MDO4.HessianDiagonalCertificate
import MDO4.MixedPrincipalData

/-! Exact negative indices and scalar coefficients at the two principal root references. -/

namespace OMA.MDO4.MixedPrincipalSeed

open Matrix QuadraticForm SpectralMatching SpectralCubic
open MixedPrincipalData (gap coefficient coefficientTable)
open scoped Matrix BigOperators

private abbrev Vec (R : Type*) := Fin 14 → R
private abbrev ZMat := Matrix (Fin 14) (Fin 14) ℤ

private def congruenceBasis : Fin 4 → Matrix (Fin 14) (Fin 14) ℤ :=
  ![![![1,86,86,87,-87040,78982,444197365,-32575535,-12655859,562991,7674321710,126537720,26347740,231117031],
     ![0,257,86,257,395780,9409798,1477338286,-931123040,-5813396,12672098,-71774535265,-235487975,-10389475,-135076049],
     ![0,0,0,0,0,0,431797191,-9488685,-8146505,29694341,20317554475,353325165,-58288605,-656525330],
     ![0,0,0,170,284673,6109161,959138277,-431714361,1113601,25651445,-72474531854,-3480212,5450726,81361482],
     ![0,0,0,0,198147,3221655,505799835,-353174169,-8393691,22178919,-10722048414,99339798,100476546,1106857222],
     ![0,0,171,257,65535,4040373,634338561,-34630275,-6764031,-9225477,11539006235,-251635925,-10389475,-135076049],
     ![0,0,0,0,0,4470966,701941662,0,0,6926526,-12799760980,295018700,-118002770,-1256349953],
     ![0,0,0,0,0,0,0,184721490,4823317,12685265,33220030719,93992557,-116533621,-1284602288],
     ![0,0,0,0,0,0,0,0,13787389,3644891,-18606711290,15539720,-219735530,-2301328008],
     ![0,0,0,0,0,0,0,0,0,25289874,-46734011020,558880930,1039340,-23186702],
     ![0,0,0,0,0,0,0,0,0,0,37681996569,-33594573,8176089,78438142],
     ![0,0,0,0,0,0,0,0,0,0,0,518280370,1039340,-23186702],
     ![0,0,0,0,0,0,0,0,0,0,0,0,144870180,1519477714],
     ![0,0,0,0,0,0,0,0,0,0,0,0,0,87208162]],
   ![![1,200,200,-411,7832,113630,314897797,74208637,-4105223,-150157,-279962606,-3782520,-31902360,-561727177],
     ![0,389,200,-389,743768,-8795230,1433622490,299456428,-2109872,3110366,-3617137727,-11638805,-77525245,339891023],
     ![0,0,0,0,0,0,333419487,75044175,-2572045,9066841,377728213,8163615,-64183695,-407455990],
     ![0,0,0,22,281973,-3234435,527212905,118263183,265853,7928809,-4135772594,122932,4896194,433219118],
     ![0,0,0,0,453963,-5674425,924931275,185234667,-2755515,6399543,-1126117122,-2751558,114702774,-119184622],
     ![0,0,189,-389,-12837,662145,-107929635,-1253307,-2299767,-2553069,475880293,-11282255,-77525245,339891023],
     ![0,0,0,0,0,619542,-100985346,0,0,1845486,-739472972,9528980,-189691250,1649558207],
     ![0,0,0,0,0,0,0,4808826,1773653,3870625,1182794801,-3007097,-130848199,187431968],
     ![0,0,0,0,0,0,0,0,4643105,869143,-944125206,-780520,-247999070,2938017848],
     ![0,0,0,0,0,0,0,0,0,8130114,-3257678228,20419030,9881060,-1007699578],
     ![0,0,0,0,0,0,0,0,0,0,2391678951,933153,7344291,-299508262],
     ![0,0,0,0,0,0,0,0,0,0,0,21559990,9881060,-1007699578],
     ![0,0,0,0,0,0,0,0,0,0,0,0,162729420,-1765798234],
     ![0,0,0,0,0,0,0,0,0,0,0,0,0,1898673878]],
   ![![1,80188,-80188,-419147,-40342312643,29922010139671,118294084730771061,328629924312825,-283975051539,-748784183693,-309085977090423,-3586812041407,18768011473245884,-62711815579068],
     ![0,74119,-86257,-148238,1895000473,63973250123155,135047531009980205,37678984360625,-32593310139,286705593771,-4968174546915129,36676389953279,16326059765871166,-53978931245418],
     ![0,0,0,0,0,0,55128721325925580,181282977821790,-153192642186,221417059396,-701555314679934,181997297954,2839114577427758,-43867333040142],
     ![0,0,0,196790,18463495628,12459587534654,26302189285654594,-81945110259120,71062441008,486860335312,-2985984256510008,23421544990088,119010446393720,2765147366268],
     ![0,0,0,0,10987252322,7503361504094,15839596135142434,115182409180634,-98986584350,383847001574,-2513328206285818,15247083891846,-278152423659320,11710477069772],
     ![0,0,12138,-148238,-25573130332,45214846362920,95448540672124120,196462595321380,-174376545804,-684674402164,4809882851965806,-38561567072986,16326059765871166,-53978931245418],
     ![0,0,0,0,0,73391428252392,154929305040799512,0,0,85372099384,41691680249544,431769281216,18728572015484964,-58163120242020],
     ![0,0,0,0,0,0,0,178695853564936,-102632020312,-632686426200,1618582331047642,-21424012923870,-676031166025810,6131777348834],
     ![0,0,0,0,0,0,0,0,53067858304,-627981429400,-258018730963240,-3003893589200,-427631353964920,44655980842900],
     ![0,0,0,0,0,0,0,0,0,478038466312,233451291795192,-1691901052112,2273122883946628,-39943245124400],
     ![0,0,0,0,0,0,0,0,0,0,2393531543721630,-17860102080050,148763057992150,-6728759273246],
     ![0,0,0,0,0,0,0,0,0,0,0,4109579971600,2273122883946628,-39943245124400],
     ![0,0,0,0,0,0,0,0,0,0,0,0,893005052993669,-2187886979215],
     ![0,0,0,0,0,0,0,0,0,0,0,0,0,40740773924324]],
   ![![1,29383,-29383,-153845,-5461496225,1599037512745,1182273795753687,17023034953335,-192811111107,-380095129421,-50164053629679,-124891255517,354905057432378,-1237333672294],
     ![0,27073,-31693,-54146,232638289,3283746201223,1303647241885531,1876944482435,-21291960771,140659792851,-772563971045053,-1287619855527,306613742871280,-1064844989224],
     ![0,0,0,0,0,0,547455903193922,9474706012410,-105212445360,102781837048,-111149573559622,-220610785842,56503344976442,-868691314804],
     ![0,0,0,72626,2512190678,616505166626,244752551150522,-4242007817310,48205653540,242893256188,-467088234232964,-768859859404,2474734559864,50112078506],
     ![0,0,0,0,1465894658,357501244526,141927994076822,5895456084422,-66464913446,189598833622,-391252911727434,-675022981630,-5737295855480,222694171706],
     ![0,0,4620,-54146,-3432098356,2389993089908,948827256693476,10064438587900,-116798220996,-340566470644,746293075755966,1222528230586,306613742871280,-1064844989224],
     ![0,0,0,0,0,3811397644560,1513124864890320,0,0,40077032488,5410733150132,13810307196,354061603520322,-1157061225094],
     ![0,0,0,0,0,0,0,9170453726608,-73075961764,-326239853876,248520821297734,347430969362,-14408103171826,157291549256],
     ![0,0,0,0,0,0,0,0,31591455772,-323348182100,-42653302868000,-106132196800,-9289490956312,910079594606],
     ![0,0,0,0,0,0,0,0,0,237471371608,32060612844812,53435053444,44803982993392,-794892202714],
     ![0,0,0,0,0,0,0,0,0,0,374421085863802,622634566734,3093418199830,-134961949204],
     ![0,0,0,0,0,0,0,0,0,0,0,28396169792,44803982993392,-794892202714],
     ![0,0,0,0,0,0,0,0,0,0,0,0,17395764417227,-45614897839],
     ![0,0,0,0,0,0,0,0,0,0,0,0,0,790408189346]]]

private def signedDiagonal : Fin 4 → Fin 14 → ℤ :=
  ![![-1028,30059748,9941940,-22456660,17718170000040,-7722202239426024,190344562999612065576,-91166220698410879560,-79499343376568808,-461311744220902008,4660600808580008858479200,47649724218964576800,458681618602116000,-56461592643849936000],
   ![-1556,55581876,-1571724,6658124,-5624982898920,826269503259816,-21953154432110051304,917140165021329480,-9512741186920440,-50102708341550760,19768620224097403374240,-61214825984810400,-11941789099983876000,-1500234354664360560000],
   ![-1778856,65520177901416,-86979828446280,12973088306678280,-33867545900201596970277408,84965487512593379387246228734560,-378633486277607641024352501280623153760,-455598908238242548064357674479360,346412903666925425799313152,32895076739025894409458842400,15122486598286134956994011669948640,1329385084550881905857026701600,818697395778307758668289213853962912,3394475716637976405138575530848],
   ![-1624380,8667854118000,-11626187958000,1596930981478620,-586646281900800109850400,219090074693047077629378253600,-34530567582296456858088677171642400,-996309375964261794993496831200,129973299223908095132839200,7760403293651186862656095200,-73128019681569914414401114281600,301796399412861567453993600,300973519356857843340257293280400,-1309004694997406953075530000]]

private def integerScore : Fin 4 → Fin 14 → ℤ :=
  ![![58,-170,-56,-892,628,-170,514,628,248,172,-512,172,628,628],
   ![274,22,-104,-1028,652,22,778,652,232,148,-608,148,652,652],
   ![962256,1035084,28497,174153,-44331,1035084,889428,-44331,-7917,-7917,137739,-7917,-44331,-44331],
   ![881490,950790,27615,166215,-41685,950790,812190,-41685,-7035,-7035,131565,-7035,-41685,-41685]]

private def scale : Fin 4 → ℤ := ![1,1,49,49]


/-- The crossed costs on the boundary of the low-root graph. -/
abbrev low {R : Type*} [Field R] : Fin 5 → R := MixedSingletonPolynomial.reference

/-- The crossed costs at the reference of the high-root graph. -/
def high {R : Type*} [Field R] : Fin 5 → R := ![1,1,3,3,1]

/-- The two principal samples on each side of the low and high roots. -/
def principal {R : Type*} [Field R] (j : Fin 4) : R := ![1/2,-1/2,359/14,345/14] j

def crossed {R : Type*} [Field R] (j : Fin 4) : Fin 5 → R :=
  if j.val < 2 then low else high

private def intHessian (j : Fin 4) : ZMat := hessian (integerScore j)

private def clearScore {R : Type*} [CommRing R] (g : Vec R) : Vec R :=
  cubic g • ones - (3 * quadratic g) • g

set_option maxRecDepth 49000 in
set_option maxHeartbeats 35000000 in
set_option Elab.async false in
private theorem seed_score_rat (j : Fin 4) :
    (Int.castRingHom ℚ) ∘ integerScore j =
      (scale j : ℚ) • clearScore (gap (Fin.cases (principal j) (crossed j) : Fin 6 → ℚ)) := by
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

private theorem seed_cast (j : Fin 4) :
    (Rat.castHom ℝ) ∘ (Fin.cases (principal j) (crossed j) : Fin 6 → ℚ) =
      Fin.cases (principal j) (crossed j) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [Function.comp_apply, Fin.cases_zero]
    fin_cases j <;> norm_num [principal]
  · simp only [Function.comp_apply, Fin.cases_succ]
    fin_cases j <;> fin_cases k <;> norm_num [crossed, MixedSingletonPolynomial.reference, high]

private theorem seed_score_real (j : Fin 4) :
    (Int.castRingHom ℝ) ∘ integerScore j =
      (scale j : ℝ) • clearScore (gap (Fin.cases (principal j) (crossed j) : Fin 6 → ℝ)) := by
  let ρ := Rat.castHom ℝ
  let G := gap (Fin.cases (principal j) (crossed j) : Fin 6 → ℚ)
  have h := congrArg (fun x : Vec ℚ => ρ ∘ x) (seed_score_rat j)
  change ρ ∘ ((Int.castRingHom ℚ) ∘ integerScore j) = ρ ∘ ((scale j : ℚ) • clearScore G) at h
  have hscale : ρ ∘ ((scale j : ℚ) • clearScore G) = (scale j : ℝ) • (ρ ∘ clearScore G) := by
    funext i
    simp [ρ, Function.comp_apply, smul_eq_mul]
  rw [hscale, map_clear] at h
  dsimp only [G] at h
  rw [MixedPrincipalData.map_gap, seed_cast] at h
  simpa [ρ, Function.comp_def] using h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 36000000 in
set_option Elab.async false in
private theorem congruence_check (j : Fin 4) :
    (congruenceBasis j)ᵀ * intHessian j * congruenceBasis j = diagonal (signedDiagonal j) := by
  fin_cases j <;> decide +kernel

private theorem diagonal_check (j : Fin 4) : ∀ i, signedDiagonal j i ≠ 0 := by
  fin_cases j <;> decide +kernel

private theorem scale_pos (j : Fin 4) : 0 < scale j := by
  fin_cases j <;> decide +kernel

/-- The exact inertia values at the four cleared principal samples. -/
theorem index (j : Fin 4) :
    sigNeg (hessian (clearScore (gap (Fin.cases (principal j) (crossed j) : Fin 6 → ℝ)))).toQuadraticForm' =
      (![7,9,5,7] j : ℕ) := by
  have h := HessianDiagonalCertificate.sigNeg_of_int_congruence _ _ _
    (diagonal_check j) (congruence_check j)
  rw [intHessian, SpectralEliminant.map_hessian, seed_score_real, hessian_smul,
    HessianDiagonalCertificate.sigNeg_pos_smul _ (by exact_mod_cast scale_pos j)] at h
  rw [h]
  fin_cases j <;> decide +kernel

private theorem cast_low :
    (Rat.castHom ℝ) ∘ (low : Fin 5 → ℚ) = (low : Fin 5 → ℝ) := by
  funext i
  fin_cases i <;> norm_num [MixedSingletonPolynomial.reference, Function.comp_apply]

private theorem cast_high :
    (Rat.castHom ℝ) ∘ (high : Fin 5 → ℚ) = (high : Fin 5 → ℝ) := by
  funext i
  fin_cases i <;> norm_num [high, Function.comp_apply]

private theorem cast_coefficient (i : ℕ) (u : Fin 5 → ℚ) :
    (Rat.castHom ℝ) (coefficient i u) = coefficient i ((Rat.castHom ℝ) ∘ u) :=
  SectionFactorization.map_value (Rat.castHom ℝ) u (coefficientTable i)

set_option maxRecDepth 69000 in
set_option maxHeartbeats 19000000 in
private theorem coeffs_low_rat :
    coefficient 0 (low : Fin 5 → ℚ) = 0 ∧ coefficient 1 (low : Fin 5 → ℚ) = 416000/9 ∧
      coefficient 2 (low : Fin 5 → ℚ) = 14000/3 := by decide +kernel

set_option maxRecDepth 69000 in
set_option maxHeartbeats 19000000 in
private theorem coeffs_high_rat :
    coefficient 0 (high : Fin 5 → ℚ) = 3520 ∧ coefficient 1 (high : Fin 5 → ℚ) = 22564 ∧
      coefficient 2 (high : Fin 5 → ℚ) = -903 := by decide +kernel

/-- The three coefficients at the low reference. -/
theorem coefficients_low :
    coefficient 0 (low : Fin 5 → ℝ) = 0 ∧ coefficient 1 (low : Fin 5 → ℝ) = 416000/9 ∧
      coefficient 2 (low : Fin 5 → ℝ) = 14000/3 := by
  have h (i : ℕ) (q : ℚ) (hq : coefficient i (low : Fin 5 → ℚ) = q) :
      coefficient i (low : Fin 5 → ℝ) = (q : ℝ) := by
    have he := congrArg (Rat.castHom ℝ) hq
    rw [cast_coefficient, cast_low] at he
    exact he
  obtain ⟨h₀,h₁,h₂⟩ := coeffs_low_rat
  exact ⟨by simpa using h 0 _ h₀, by simpa using h 1 _ h₁, by simpa using h 2 _ h₂⟩

/-- The three coefficients at the high reference. -/
theorem coefficients_high :
    coefficient 0 (high : Fin 5 → ℝ) = 3520 ∧ coefficient 1 (high : Fin 5 → ℝ) = 22564 ∧
      coefficient 2 (high : Fin 5 → ℝ) = -903 := by
  have h (i : ℕ) (q : ℚ) (hq : coefficient i (high : Fin 5 → ℚ) = q) :
      coefficient i (high : Fin 5 → ℝ) = (q : ℝ) := by
    have he := congrArg (Rat.castHom ℝ) hq
    rw [cast_coefficient, cast_high] at he
    exact he
  obtain ⟨h₀,h₁,h₂⟩ := coeffs_high_rat
  exact ⟨by simpa using h 0 _ h₀, by simpa using h 1 _ h₁, by simpa using h 2 _ h₂⟩

end OMA.MDO4.MixedPrincipalSeed
