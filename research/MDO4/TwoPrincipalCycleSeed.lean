import MDO4.HessianDiagonalCertificate
import MDO4.HessianRadialFamily
import MDO4.SixSectionData

/-! Integral inertia seeds on the two sides of the two-principal root. -/

namespace OMA.MDO4.TwoPrincipalCycleSeed

open Matrix QuadraticForm SpectralMatching SpectralCubic
open HessianRadialFamily (gap clearedReal)
open scoped BigOperators Matrix

private abbrev Vec (R : Type*) := Fin 14 → R
private abbrev axes : Fin 6 ↪ Fin 13 := SixSectionData.axes 46
private abbrev terms := SixSectionData.terms 46

/-- The two crossing scales used on the two sides of the root at ten. -/
def sampleScale {R : Type*} [Field R] (j : Fin 2) : R := ![9,11] j

def sample {R : Type*} [Field R] (j : Fin 2) : Fin 6 → R :=
  ![4,1/8,sampleScale j,sampleScale j,1,1]

def reference {R : Type*} [Field R] : Fin 6 → R := ![4,1/8,10,10,1,1]

private def congruenceBasis : Fin 2 → Matrix (Fin 14) (Fin 14) ℤ :=
  ![![![1,1021,-1021,-34693,-69163452,159264020628,627195234066953,1444984546555,9339063940027,68236276661381,1041823543530,14678075634668,-6078721045204,-34417302327],
     ![0,431,-6331,-16972,-30892901,-109453046321,-11492569863705,-30881491179,177956871540,1324317662220,-44326401797601,162259621545,-113627522211,2014756176],
     ![0,0,0,0,0,0,610472511901013,1408136768623,9124645410982,66823283338346,1175754880992,10442547704197,-13027738692911,-10222603272],
     ![0,0,0,24462,48569301,-129260057823,-13572306071415,-33819828021,-66098870985,-463298034255,-36604265047785,-200842684665,-237777521341,3867362784],
     ![0,0,0,0,561001,-42126135563,-4423244234115,5682267759,48312574695,280712281185,-7722958969930,-3892994911391,-3305124584531,2593079840],
     ![0,0,5900,7490,12066390,182548251486,19167566406030,43990787610,20750401350,185118831450,44287759189443,162259621545,-113627522211,2014756176],
     ![0,0,0,0,0,74402836416,7812297823680,0,0,289463378400,-254188582648,61550490680,-3284070807144,31280383868],
     ![0,0,0,0,0,0,0,16551478440,1978182079650,14108654614950,8735971160812,-873590747391,1906590499949,-57006095840],
     ![0,0,0,0,0,0,0,0,1762709331705,12632302194015,254996384082,2717463747600,4690543576032,-47403065388],
     ![0,0,0,0,0,0,0,0,0,185327163000,-162742690110,-3892606310521,-6192173882357,23529960024],
     ![0,0,0,0,0,0,0,0,0,0,36565915047689,101097731735,283393987107,-2092554784],
     ![0,0,0,0,0,0,0,0,0,0,0,3932013636871,-6192173882357,23529960024],
     ![0,0,0,0,0,0,0,0,0,0,0,0,978077493424,-2571569943],
     ![0,0,0,0,0,0,0,0,0,0,0,0,0,6236192724]],
   ![![1,1267,-1267,-54909,-159356846,3157300654178,20961735883785107,40824981135029,100732577928113,79939107294491,134834486206,1915980475383524,3564611762057978,204785472947],
     ![0,367,-11167,-26738,-64778089,-2627442298673,-2251718049962761,-4489302882415,-1921234292908,-621379083556,-9053413349405,18476906054039,-91387196535181,68059557872],
     ![0,0,0,0,0,0,18255929223154561,36033432117367,93980040332076,77609819784932,62572885116,674585611640471,2596810957751666,-152191851928],
     ![0,0,0,43934,126683689,-2872714237327,-2461916101389239,-4902349007633,-8202152466999,-6210688726093,-7618066091625,-120813599065663,-247222906484957,18069188672],
     ![0,0,0,0,2053489,-767545381927,-657786392311439,712701561463,1558472009367,1380706629869,-1436097470946,-1147423092167173,175961103998936,1367079872],
     ![0,0,10800,17196,37263732,3710388047124,3179802556385268,5554041222444,2214645197796,2161030050572,9042051029379,18476906054039,-91387196535181,68059557872],
     ![0,0,0,0,0,1370951683200,1174905592502400,0,0,4211192417600,-29095293432,101067296932904,-767065255122040,320545177172],
     ![0,0,0,0,0,0,0,1958175987504,58883999174484,48258780572588,1471916422080,-34277900740741,2215311211880624,-165315800128],
     ![0,0,0,0,0,0,0,0,51966791847977,42580291496339,121004723674,1020383092140896,1869404265558214,138243228572],
     ![0,0,0,0,0,0,0,0,0,3872308907600,-26753933982,-1092884201068435,-576994018749406,-33004220728],
     ![0,0,0,0,0,0,0,0,0,0,7609574838141,-28051499780127,-77277064161483,4178948672],
     ![0,0,0,0,0,0,0,0,0,0,0,1185818400072189,-576994018749406,-33004220728],
     ![0,0,0,0,0,0,0,0,0,0,0,0,284837825142578,229037523347],
     ![0,0,0,0,0,0,0,0,0,0,0,0,0,291035868572]]]

private def signedDiagonal : Fin 2 → Fin 14 → ℤ :=
  ![![-10344,3600746400,-102182666400,164678477544,-626100984483186240,136262659318307050271068224,-1502295818984335229238527169600,8262486165515639234264640,-90312444297778789194444000,4797873367187346150025356000,-327728940133362473118338293104,43565381468453117905870451712,-52730929542372243796917860352,1585441018909051063271424],
   ![-8808,7134480000,-427038480000,1082615828712,-8445702602948054400,75083990690591441450121225600,-55145361878714193581600084020694400,183168223099788922235422934400,-443155373589326424455870280000,344759505816752003539827720000,15491113922393042390370061200,4863829450904838339759612910684800,4027389098428504495984108248889200,264686489179739853408000000]]

private def integerScore : Fin 2 → Vec ℤ :=
  ![![8181,19332,924,15084,-492,19332,5172,-492,924,-492,15084,-492,-315,924],
   ![8229,26004,-996,20604,-2796,26004,4404,-2796,-996,-2796,20604,-2796,-2571,-996]]

private def clearScore {R : Type*} [CommRing R] (g : Vec R) : Vec R :=
  cubic g • ones - (3 * quadratic g) • g

set_option maxRecDepth 60000
set_option maxHeartbeats 35000000
set_option Elab.async false

private theorem sample_check (j : Fin 2) : (Int.castRingHom ℚ) ∘ integerScore j =
    (16 : ℚ) • clearScore (gap axes (sample j : Fin 6 → ℚ)) := by
  fin_cases j <;> decide +kernel

private theorem map_clear {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (g : Vec R) :
    φ ∘ clearScore g = clearScore (φ ∘ g) := by
  have hc : φ (cubic g) = cubic (φ ∘ g) := SpectralEliminant.map_polar φ g g g
  have ho : φ ∘ (ones : Vec R) = (ones : Vec S) := by funext i; simp [ones]
  have hq : φ (quadratic g) = quadratic (φ ∘ g) := by simp only [quadratic, SpectralEliminant.map_polar, ho]
  funext i
  simp only [clearScore, Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    ones, mul_one, map_sub, map_mul, map_ofNat, hc, hq]

private theorem cast_sample (j : Fin 2) :
    (Rat.castHom ℝ) ∘ (sample j : Fin 6 → ℚ) = (sample j : Fin 6 → ℝ) := by
  funext i
  fin_cases j <;> fin_cases i <;>
    norm_num [sample, sampleScale, Function.comp_apply, Matrix.cons_val_succ', Matrix.cons_val_zero']

private theorem sample_real (j : Fin 2) : (Int.castRingHom ℝ) ∘ integerScore j =
    (16 : ℝ) • clearScore (gap axes (sample j : Fin 6 → ℝ)) := by
  let ρ := Rat.castHom ℝ
  let G := gap axes (sample j : Fin 6 → ℚ)
  have h := congrArg (fun x : Vec ℚ => ρ ∘ x) (sample_check j)
  change ρ ∘ ((Int.castRingHom ℚ) ∘ integerScore j) = ρ ∘ ((16 : ℚ) • clearScore G) at h
  have hscale : ρ ∘ ((16 : ℚ) • clearScore G) = (16 : ℝ) • (ρ ∘ clearScore G) := by
    funext i
    simp [ρ, Function.comp_apply, smul_eq_mul]
  rw [hscale, map_clear] at h
  have hG : ρ ∘ G = gap axes (sample j : Fin 6 → ℝ) := by
    dsimp only [G]
    rw [HessianRadialFamily.map_gap, cast_sample]
  rw [hG] at h
  simpa [ρ, Function.comp_def] using h

private theorem congruence_check (j : Fin 2) :
    (congruenceBasis j)ᵀ * hessian (integerScore j) * congruenceBasis j = diagonal (signedDiagonal j) := by
  fin_cases j <;> decide +kernel

private theorem diagonal_check (j : Fin 2) : ∀ i, signedDiagonal j i ≠ 0 := by
  fin_cases j <;> decide +kernel

/-- The exact inertia of either real cleared seed Hessian. -/
theorem index (j : Fin 2) :
    sigNeg (clearedReal (gap axes (sample j : Fin 6 → ℝ))).toQuadraticForm' = (![7,5] j : ℕ) := by
  have h := HessianDiagonalCertificate.sigNeg_of_int_congruence _ _ _
    (diagonal_check j) (congruence_check j)
  rw [SpectralEliminant.map_hessian, sample_real, hessian_smul,
    HessianDiagonalCertificate.sigNeg_pos_smul _ (show (0 : ℝ) < 16 by norm_num)] at h
  change sigNeg (hessian (clearScore (gap axes (sample j : Fin 6 → ℝ)))).toQuadraticForm' = _
  rw [h]
  fin_cases j <;> decide +kernel

private theorem reference_rat : SectionPolynomial.value (reference : Fin 6 → ℚ) terms = 0 := by
  decide +kernel

theorem reference_zero : SectionPolynomial.value (reference : Fin 6 → ℝ) terms = 0 := by
  have ha : (Rat.castHom ℝ) ∘ (reference : Fin 6 → ℚ) = (reference : Fin 6 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [reference, Function.comp_apply, Matrix.cons_val_succ', Matrix.cons_val_zero']
  have h := congrArg (Rat.castHom ℝ) reference_rat
  rwa [SectionFactorization.map_value, ha, map_zero] at h

end OMA.MDO4.TwoPrincipalCycleSeed
