import MDO4.MixedSingletonPolynomial
import MDO4.FiveChamberCoordinates

/-! A positive singleton-root bound and a negative paired discriminant on its interval. -/
namespace OMA.MDO4.PairedMixedSingletonSigns

open SectionExpression (Expr checkNonnegativeAt nonneg_of_checkNonnegativeAt)
open FiveChamberCertificate (constant coordinate sub constant_value coordinate_value sub_value)
open FiveChamberCoordinates (power power_value)
open MixedSingletonPolynomial (coeffAt terms positive_coeff_at)
open Matrix

def K {R : Type*} [CommRing R] (b c d e f : R) : R := (1+b+c)*(1+d+e+f)+(d+e)*f
def P₀ {R : Type*} [CommRing R] (b c d e f : R) : R :=
  K b c d e f+b*c*(1+d+e+f)+d*e*(1+b+c+f)+b*d*f+c*e*f

/-- The three fixed complementary products, with a common affine height eliminated. -/
def A₀ {R : Type*} [CommRing R] (b c d e f : R) : R :=
  K b c d e f*(K b c d e f-b*d-c*e+b*c+d*e)-P₀ b c d e f*(1+b+c+d+e)
def A₁ {R : Type*} [CommRing R] (b c d e f : R) : R :=
  K b c d e f*(1+c+e)-(1+c)*(1+e)*(1+b+c+d+e)

def aProduct {R : Type*} [CommRing R] (v u b c d e f : R) : R := A₀ b c d e f*v+A₁ b c d e f*u
def bProduct {R : Type*} [CommRing R] (v u b e f : R) : R :=
  let l := b*(e+f)+e*f+f
  l*((l+1+b+e)*v+(1+e)*u)
def cProduct {R : Type*} [CommRing R] (v u c d f : R) : R :=
  let l := c*(d+f)+d*f
  (l+d)*((l+c)*v+c*u)

def numerator {R : Type*} [CommRing R] (c e : R) : R := 2*c*e
def denominator {R : Type*} [CommRing R] (c e : R) : R := c*e+c+e

private def qAtBound : Expr 5 :=
  let c := coordinate 1
  let e := coordinate 3
  let n := Expr.mul (.mul (constant 2) c) e
  let d := Expr.add (.add (.mul c e) c) e
  let q := fun i => Expr.table (MixedSingletonPolynomial.powerTerms i terms)
  .add (.add (.mul (power d 3) (q 0)) (.mul (.mul n (power d 2)) (q 1)))
    (.add (.mul (.mul (power n 2) d) (q 2)) (.mul (power n 3) (q 3)))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 55000000 in
private theorem q_checked : checkNonnegativeAt ![3,6,3,6,3] 25
    (sub qAtBound (power (coordinate 3) 3)) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem root_lt_bound (u : Fin 5 → ℝ) (hu : ∀ i, 0 < u i) (a : ℝ)
    (hq : SectionPolynomial.value (Fin.cases a u) terms = 0) :
    a < numerator (u 1) (u 3) / denominator (u 1) (u 3) := by
  let n := numerator (u 1) (u 3)
  let d := denominator (u 1) (u 3)
  let t := n/d
  have hc := hu 1
  have he := hu 3
  have hd : 0 < d := by dsimp [d,denominator]; positivity
  have ht : 0 ≤ t := by dsimp [t,n,numerator]; positivity
  have htEq : t*d = n := div_mul_cancel₀ _ hd.ne'
  have hqB := nonneg_of_checkNonnegativeAt _ _ _ q_checked u (fun i => (hu i).le)
  simp only [sub_value,power_value,coordinate_value] at hqB
  have hp : 0 < qAtBound.value u := lt_of_lt_of_le (pow_pos (hu 3) 3) (sub_nonneg.mp hqB)
  have hv : qAtBound.value u = d^3 * SectionPolynomial.value (Fin.cases t u) terms := by
    rw [MixedSingletonPolynomial.value_expansion]
    simp only [qAtBound,Expr.value,constant_value,coordinate_value,power_value,Int.cast_ofNat,
      ← MixedSingletonPolynomial.coeffAt_eq_powerTerms]
    change d^3*coeffAt 0 u + n*d^2*coeffAt 1 u + (n^2*d*coeffAt 2 u+n^3*coeffAt 3 u) = _
    rw [← htEq]
    ring
  have hp' := pos_of_mul_pos_right (hv ▸ hp) (pow_pos hd 3).le
  by_contra! hta
  change t ≤ a at hta
  have h₁ : 0 ≤ coeffAt 1 u := (positive_coeff_at (0:Fin 3) u (fun i => (hu i).le)).le
  have h₂ : 0 ≤ coeffAt 2 u := (positive_coeff_at (1:Fin 3) u (fun i => (hu i).le)).le
  have h₃ : 0 ≤ coeffAt 3 u := (positive_coeff_at (2:Fin 3) u (fun i => (hu i).le)).le
  rw [MixedSingletonPolynomial.value_expansion] at hp' hq
  linarith only [hp',hq,mul_le_mul_of_nonneg_right hta h₁,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hta 2) h₂,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hta 3) h₃]

private def margin : Expr 6 :=
  let u := coordinate 0
  let b := coordinate 1
  let c := coordinate 2
  let d := coordinate 3
  let e := coordinate 4
  let f := coordinate 5
  let one := constant 1
  let s := Expr.add (.add (.add (.add one b) c) d) e
  let ef := Expr.add e f
  let df := Expr.add d f
  let k := Expr.add (.mul (.add (.add one b) c) (.add (.add one d) ef)) (.mul (.add d e) f)
  let p := Expr.add (.add (.add (.add k (.mul (.mul b c) (.add (.add one d) ef)))
    (.mul (.mul d e) (.add (.add (.add one b) c) f))) (.mul (.mul b d) f)) (.mul (.mul c e) f)
  let n := Expr.mul (.mul (.mul (constant 2) c) e) u
  let v := Expr.mul (.add (.add (.mul c e) c) e) (.add one u)
  let a₀ := sub (.mul k (.add (sub (sub k (.mul b d)) (.mul c e)) (.add (.mul b c) (.mul d e)))) (.mul p s)
  let a₁ := sub (.mul k (.add (.add one c) e)) (.mul (.mul (.add one c) (.add one e)) s)
  let A := Expr.add (.mul a₀ v) (.mul a₁ n)
  let L := Expr.add (.add (.mul b ef) (.mul e f)) f
  let M := Expr.add (.mul c df) (.mul d f)
  let B := Expr.mul L (.add (.mul (.add (.add (.add L one) b) e) v) (.mul (.add one e) n))
  let C := Expr.mul (.add M d) (.add (.mul (.add M c) v) (.mul c n))
  sub (.mul (constant 4) (.mul B C)) (power (sub (sub A B) C) 2)

private def anchor : Expr 6 :=
  .mul (.mul (coordinate 2) (coordinate 3)) (.mul (power (coordinate 4) 2) (coordinate 5))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 42000000 in
private theorem margin_checked : checkNonnegativeAt ![2,4,6,4,6,4] 27
    (sub margin anchor) = true := by decide +kernel

private theorem margin_value (u b c d e f : ℝ) :
    let v := denominator c e*(1+u)
    let n := numerator c e*u
    let A := aProduct v n b c d e f
    let B := bProduct v n b e f
    let C := cProduct v n c d f
    margin.value ![u,b,c,d,e,f] = 4*B*C-(A-B-C)^2 := by
  simp only [margin,Expr.value,constant_value,coordinate_value,power_value,sub_value,
    denominator,numerator,aProduct,bProduct,cProduct,A₀,A₁,K,P₀,Int.cast_ofNat,Int.cast_one,Matrix.cons_val]
  ring

/-- The original complementary products on the singleton-root interval have negative discriminant. -/
theorem paired_neg (a b c d e f : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) (hf : 0 < f) (hcap : a < numerator c e / denominator c e) :
    0 < 4*bProduct 1 a b e f*cProduct 1 a c d f -
      (aProduct 1 a b c d e f-bProduct 1 a b e f-cProduct 1 a c d f)^2 := by
  let n := numerator c e
  let v := denominator c e
  have hv : 0 < v := by dsimp [v,denominator]; positivity
  have hk : 0 < n-a*v := sub_pos.mpr ((lt_div_iff₀ hv).mp hcap)
  let u := a*v/(n-a*v)
  have hu : 0 ≤ u := div_nonneg (mul_nonneg ha hv.le) hk.le
  have heu : u*(n-a*v) = a*v := div_mul_cancel₀ _ hk.ne'
  have har : a*(v*(1+u)) = n*u := by linear_combination -heu
  have h : ∀ i : Fin 6, 0 ≤ (![u,b,c,d,e,f] : Fin 6 → ℝ) i := by
    intro i
    fin_cases i
    exacts [hu,hb,hc.le,hd.le,he.le,hf.le]
  have hn := nonneg_of_checkNonnegativeAt _ _ _ margin_checked _ h
  simp only [sub_value,anchor,Expr.value,coordinate_value,power_value,Matrix.cons_val] at hn
  have hp : 0 < margin.value ![u,b,c,d,e,f] :=
    lt_of_lt_of_le (by positivity : 0 < (c*d)*(e^2*f)) (sub_nonneg.mp hn)
  rw [margin_value] at hp
  change 0 < 4*bProduct (v*(1+u)) (n*u) b e f*cProduct (v*(1+u)) (n*u) c d f -
    (aProduct (v*(1+u)) (n*u) b c d e f-bProduct (v*(1+u)) (n*u) b e f-
      cProduct (v*(1+u)) (n*u) c d f)^2 at hp
  rw [← har] at hp
  have heq (v a b c d e f : ℝ) :
      4*bProduct v (a*v) b e f*cProduct v (a*v) c d f-
        (aProduct v (a*v) b c d e f-bProduct v (a*v) b e f-cProduct v (a*v) c d f)^2 =
      v^2*(4*bProduct 1 a b e f*cProduct 1 a c d f-
        (aProduct 1 a b c d e f-bProduct 1 a b e f-cProduct 1 a c d f)^2) := by
    unfold aProduct bProduct cProduct
    ring
  rw [heq] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

end OMA.MDO4.PairedMixedSingletonSigns
