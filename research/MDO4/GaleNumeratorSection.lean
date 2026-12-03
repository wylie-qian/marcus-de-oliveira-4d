import MDO4.GaleNumeratorSectionCircuit
import MDO4.GaleEvaluationCorrect

/-! Specialize the degree-ten numerator to an arbitrary physical section. -/
namespace OMA.MDO4.GaleNumeratorSection

open scoped BigOperators
open BlockGapCoordinates (exceptionalInt ordinaryInt exceptional ordinary)
open GaleFourierChart (chart parametersTimesTwelve constantTimesTwelve)
open GaleHeightNumerator (numerator)
open GaleMatchingCoordinates (extend)
open GalePackedHomogeneous (Expr)
open GaleSectionValue (cachedRows rowBase rowAxes rowHeight)
open SpectralCubic (ones)
open SpectralMatching (basisIndex)

variable {s : ℕ} {R : Type*} [CommRing R]

private def basis (a : Fin 14) (j : Fin 14) : ℤ :=
  Fin.lastCases (exceptionalInt (basisIndex j)) (fun i => ordinaryInt i (basisIndex j)) a

/-- The canonical gap made homogeneous in the last variable. -/
def homogeneousGap (axes : Fin s → Fin 13) (x : Fin (s+1) → R) : Fin 14 → R :=
  x (Fin.last s) • (fun j => (basis (Fin.last 13) j : R)) +
    ∑ i, x i.castSucc • (fun j => (basis (axes i).castSucc j : R))

/-- The actual affine section of normalized scores. -/
def sectionGap (axes : Fin s → Fin 13) (x : Fin s → R) : Fin 14 → R :=
  homogeneousGap axes (Fin.snoc x 1)

theorem sectionGap_apply (axes : Fin s → Fin 13) (x : Fin s → R) (j : Fin 14) :
    sectionGap axes x j = (exceptionalInt (basisIndex j) : R) +
      ∑ i, x i * (ordinaryInt (axes i) (basisIndex j) : R) := by
  simp [sectionGap, homogeneousGap, basis, smul_eq_mul]
  rfl

theorem sectionGap_integer (axes : Fin s → Fin 13) (x : Fin s → ℤ) :
    sectionGap axes x = GaleIndexedGap.gap axes x := by
  funext j
  rw [sectionGap_apply]
  rfl

private def affineCode (axes : Fin s → Fin 13) (c : Fin 14 → ℤ) : Expr (s+1) 1 :=
  c (Fin.last 13) • Expr.var (Fin.last s) + sumCode (fun i => c (axes i).castSucc • Expr.var i.castSucc)

private theorem eval_affineCode (axes : Fin s → Fin 13) (c : Fin 14 → ℤ) (x : Fin (s+1) → R)
    (L : (Fin 14 → R) →ₗ[R] R) (hL : ∀ a, (c a : R) = L (fun j => (basis a j : R))) :
    (affineCode axes c).eval x = L (homogeneousGap axes x) := by
  simp only [affineCode, Expr.eval_add, Expr.eval_scale, Expr.eval_var, eval_sumCode, homogeneousGap,
    map_add, map_sum, map_smul, smul_eq_mul, hL]
  congr 1
  · exact mul_comm _ _
  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private def parametersLinear : (Fin 14 → R) →ₗ[R] (Fin 13 → R) where
  toFun := parametersTimesTwelve
  map_add' x y := by
    funext j
    simp [GaleFourierChart.parametersTimesTwelve_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    funext j
    simp only [GaleFourierChart.parametersTimesTwelve_apply, Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private def chartLinear : (Fin 13 → R) →ₗ[R] (Fin 14 → R) where
  toFun := chart
  map_add' x y := by
    funext j
    simp [chart, mul_add, Finset.sum_add_distrib]
  map_smul' a x := GaleFourierChart.chart_smul a x

private def extendLinear (m : Fin 105) : (Fin 14 → R) →ₗ[R] R where
  toFun := fun x => extend x m
  map_add' x y := by simp [extend, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [extend, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem parameters_cast (g : Fin 14 → ℤ) (j : Fin 13) :
    ((parametersTimesTwelve g j : ℤ) : R) = parametersTimesTwelve (fun i => (g i : R)) j := by
  simp [GaleFourierChart.parametersTimesTwelve_apply, Int.cast_sum, Int.cast_mul]

private theorem chart_cast (u : Fin 13 → ℤ) (j : Fin 14) :
    ((chart u j : ℤ) : R) = chart (fun i => (u i : R)) j := by
  simp [chart, Int.cast_sum, Int.cast_mul]

private theorem extend_cast (g : Fin 14 → ℤ) (m : Fin 105) :
    ((extend g m : ℤ) : R) = extend (fun i => (g i : R)) m := by
  simp [extend, Int.cast_sum, Int.cast_mul]

-- Each nibble records a Fourier coefficient increased by eight.
private def parameterRows : Array ℕ := #[
  0x86666668888ccc, 0xecccccc8888666, 0x8cc666688886c6, 0x86666cc8888c66,
  0xe888888bbbb8e8, 0x888882eb55b888, 0x888888855bb888, 0x8888888b55b888,
  0xe888888bbbb88e, 0x82e88885b5b888, 0x8882e8855bb888, 0x88888885b5b888,
  0xe888888bbbbe88]

private def parameterCoefficient (j : Fin 13) (a : Fin 14) : ℤ :=
  (((parameterRows[j.val]! >>> (4*a.val)) % 16 : ℕ) : ℤ)-8

private theorem parameterCoefficient_eq (j : Fin 13) (a : Fin 14) :
    parameterCoefficient j a = parametersTimesTwelve (basis a) j := by
  revert a
  fin_cases j <;> decide +kernel

private def constantRow : Fin 14 → ℤ :=
  open scoped Matrix in ![2,2,2,3,3,3,3,2,2,2,2,2,2,6]

private theorem constantRow_eq (a : Fin 14) : constantRow a = constantTimesTwelve (basis a) := by
  revert a
  decide +kernel

def parameterCode (axes : Fin s → Fin 13) (j : Fin 13) : Expr (s+1) 1 :=
  affineCode axes (parameterCoefficient j)

theorem eval_parameterCode (axes : Fin s → Fin 13) (x : Fin (s+1) → R) (j : Fin 13) :
    (parameterCode axes j).eval x = parametersTimesTwelve (homogeneousGap axes x) j :=
  eval_affineCode axes _ x ((LinearMap.proj j).comp parametersLinear)
    (fun a => by rw [parameterCoefficient_eq]; exact parameters_cast (basis a) j)

private def sourceCoefficient (m : Fin 105) (a : Fin 14) : ℤ :=
  let r := cachedRows[m.val]!
  Fin.lastCases (rowBase r) (fun j => (rowAxes r)[j.val]!) a

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem source_header (m : Fin 105) :
    rowBase cachedRows[m.val]! = extend (basis (Fin.last 13)) m ∧
    rowHeight cachedRows[m.val]! = extend (ones : Fin 14 → ℤ) m := by
  revert m
  decide +kernel

private theorem sourceCoefficient_eq (m : Fin 105) (a : Fin 14) :
    sourceCoefficient m a = extend (basis a) m := by
  refine Fin.lastCases ?_ (fun j => ?_) a
  · exact (source_header m).1
  · have he : basis j.castSucc = fun i => ordinaryInt j (basisIndex i) := by
      funext i
      simp [basis]
    simpa only [sourceCoefficient, Fin.lastCases_castSucc, he] using
      GaleEvaluationCorrect.ordinary_matching j m

private def centeredCoefficient (m : Fin 105) (a : Fin 14) : ℤ :=
  12 * sourceCoefficient m a - constantRow a * rowHeight cachedRows[m.val]!

private theorem centeredCoefficient_eq (m : Fin 105) (a : Fin 14) :
    centeredCoefficient m a = extend (chart (parametersTimesTwelve (basis a))) m := by
  let g := basis a
  have he : chart (parametersTimesTwelve g) = (12:ℤ) • g-constantTimesTwelve g • ones := by
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one]
    linarith only [GaleFourierChart.recover_timesTwelve g j]
  rw [centeredCoefficient, sourceCoefficient_eq, constantRow_eq, (source_header m).2]
  change _ = extend (chart (parametersTimesTwelve g)) m
  rw [he]
  change _ = extendLinear m ((12:ℤ) • g-constantTimesTwelve g • ones)
  simp only [map_sub, map_smul, smul_eq_mul]
  rfl

def centeredCode (axes : Fin s → Fin 13) (m : Fin 105) : Expr (s+1) 1 :=
  affineCode axes (centeredCoefficient m)

theorem eval_centeredCode (axes : Fin s → Fin 13) (x : Fin (s+1) → R) (m : Fin 105) :
    (centeredCode axes m).eval x = extend (chart (parametersTimesTwelve (homogeneousGap axes x))) m := by
  apply eval_affineCode axes _ x ((extendLinear m).comp (chartLinear.comp parametersLinear))
  intro a
  rw [centeredCoefficient_eq, extend_cast]
  have h : (fun j => ((chart (parametersTimesTwelve (basis a)) j : ℤ) : R)) =
      chart (parametersTimesTwelve (fun j => (basis a j : R))) := by
    funext j
    rw [chart_cast, funext (parameters_cast (basis a))]
  rw [h]
  rfl

/-- The selected matching of the actual homogeneous gap. -/
def selectedCode (axes : Fin s → Fin 13) : Expr (s+1) 1 := affineCode axes (sourceCoefficient 2)

theorem eval_selectedCode (axes : Fin s → Fin 13) (x : Fin (s+1) → R) :
    (selectedCode axes).eval x = extend (homogeneousGap axes x) 2 := by
  apply eval_affineCode axes _ x (extendLinear 2)
  intro a
  rw [sourceCoefficient_eq, extend_cast]
  rfl

/-- A checked comparison of this homogeneous expression covers the entire physical section. -/
def sectionNumerator (axes : Fin s → Fin 13) : Expr (s+1) 10 :=
  numeratorCode (parameterCode axes) (centeredCode axes)

theorem eval_sectionNumerator (axes : Fin s → Fin 13) (x : Fin (s+1) → R) :
    (sectionNumerator axes).eval x = numerator (homogeneousGap axes x) := by
  have h : (fun j => (parameterCode axes j).eval x) = parametersTimesTwelve (homogeneousGap axes x) :=
    funext (eval_parameterCode axes x)
  have hcenter (j : Fin 105) : (centeredCode axes j).eval x = extend (chart (fun i => (parameterCode axes i).eval x)) j := by
    rw [h, eval_centeredCode]
  rw [sectionNumerator, eval_numeratorCode _ _ _ hcenter, h, numerator]

theorem eval_sectionNumerator_at (axes : Fin s → Fin 13) (x : Fin s → R) :
    (sectionNumerator axes).eval (Fin.snoc x 1) = numerator (sectionGap axes x) :=
  eval_sectionNumerator axes (Fin.snoc x 1)

end OMA.MDO4.GaleNumeratorSection
