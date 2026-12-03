import MDO4.GaleHeightNumerator
import MDO4.GalePackedHomogeneous

/-! A degree-ten expression for the height numerator, given linear matching scores. -/
namespace OMA.MDO4.GaleNumeratorSection

open scoped BigOperators Matrix
open GalePackedHomogeneous (Expr)
open GaleCubicHeight (heightCoefficient slopes κ)
open GaleFourierChart (chart actualSlope S T)
open GaleHeightNumerator (chartNumerator halfQuadratic height chartCoefficient middle leading matchingFactor)
open GaleIndexedQuartic (rectangleValues cells termSign termIndices)
open GaleMatchingCoordinates (extend)

variable {n d : ℕ} {R : Type*} [CommRing R]

def sumCode {m : ℕ} (f : Fin m → Expr n d) : Expr n d := ((List.finRange m).map f).sum

theorem eval_sumCode {m : ℕ} (f : Fin m → Expr n d) (x : Fin n → R) :
    (sumCode f).eval x = ∑ i, (f i).eval x := by
  simp only [sumCode, Expr.eval_listSum, List.map_map, Function.comp_apply,
    ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

private def rectangleCode (g : Fin 105 → Expr n 1) (j : Fin 35) : Expr n 2 :=
  let w i := g (cells j i)
  (w 1).mul (w 2) - (w 0).mul (w 3)

private def active (j : Fin 35) : Bool :=
  (9 ≤ j.val && j.val ≤ 14) || (19 ≤ j.val && j.val ≤ 30)

private def slopeCode (g : Fin 105 → Expr n 1) (j : Fin 35) : Expr n 1 :=
  if active j then g (cells j 0) else 0

private theorem eval_rectangle (g : Fin 105 → Expr n 1) (x : Fin n → R)
    (w : Fin 14 → R) (hg : ∀ j, (g j).eval x = extend w j) (j : Fin 35) :
    (rectangleCode g j).eval x = rectangleValues w j := by
  simp only [rectangleCode, rectangleValues, Expr.eval_mul, Expr.eval_sub, hg]

private theorem eval_slope (g : Fin 105 → Expr n 1) (x : Fin n → R)
    (w : Fin 14 → R) (hg : ∀ j, (g j).eval x = extend w j) (j : Fin 35) :
    (slopeCode g j).eval x = actualSlope w j := by
  change (if active j then g (cells j 0) else 0).eval x =
    (if active j then extend w (cells j 0) else 0)
  split <;> simp [hg]

private def term0 (u : Fin 6 → Expr n 2) : Expr n 8 :=
  let a := (u 0).mul (u 1)
  let b := (u 2).mul (u 3)
  let c := (u 4).mul (u 5)
  let t := a-b-c
  t.mul t - (4:ℤ) • (b.mul c)

private def term1 (u : Fin 6 → Expr n 2) (v : Fin 6 → Expr n 1) : Expr n 7 :=
  let a := (u 0).mul (u 1)
  let b := (u 2).mul (u 3)
  let c := (u 4).mul (u 5)
  let m i j := (u i).mul (v j) + (v i).mul (u j)
  (2:ℤ) • ((a-b-c).mul (m 0 1-m 2 3-m 4 5)) -
    (4:ℤ) • ((b.mul (m 4 5)) + (m 2 3).mul c)

private def coefficient0 (u : Fin 35 → Expr n 2) : Expr n 8 :=
  sumCode fun j => termSign j • term0 (u ∘ termIndices j)

private def coefficient1 (u : Fin 35 → Expr n 2) (v : Fin 35 → Expr n 1) : Expr n 7 :=
  sumCode fun j => termSign j • term1 (u ∘ termIndices j) (v ∘ termIndices j)

private theorem eval_coefficient0 (u : Fin 35 → Expr n 2) (v : Fin 35 → R) (x : Fin n → R) :
    (coefficient0 u).eval x = heightCoefficient (fun j => (u j).eval x) v 0 := by
  let w := fun j => (u j).eval x
  change _ = ∑ j, (termSign j : R)*(((w (termIndices j 0)*w (termIndices j 1)-
    w (termIndices j 2)*w (termIndices j 3)-w (termIndices j 4)*w (termIndices j 5))^2)-
      4*(w (termIndices j 2)*w (termIndices j 3))*(w (termIndices j 4)*w (termIndices j 5)))
  rw [coefficient0, eval_sumCode]
  apply Finset.sum_congr rfl
  intro j _
  simp only [term0, Expr.eval_scale, Expr.eval_mul, Expr.eval_sub, Function.comp_apply, w,
    Int.cast_ofNat]
  ring

private theorem eval_coefficient1 (u : Fin 35 → Expr n 2) (v : Fin 35 → Expr n 1) (x : Fin n → R) :
    (coefficient1 u v).eval x = heightCoefficient (fun j => (u j).eval x) (fun j => (v j).eval x) 1 := by
  let c j a b := GaleQuarticHeight.pairCoefficients ((u (termIndices j a)).eval x)
      ((v (termIndices j a)).eval x) ((u (termIndices j b)).eval x) ((v (termIndices j b)).eval x)
  change _ = ∑ j, (termSign j : R)*GaleQuarticHeight.discriminantCoefficients (c j 0 1) (c j 2 3) (c j 4 5) 1
  rw [coefficient1, eval_sumCode]
  apply Finset.sum_congr rfl
  intro j _
  simp only [term1, Expr.eval_scale, Expr.eval_mul, Expr.eval_add, Expr.eval_sub, Function.comp_apply,
    c, GaleQuarticHeight.pairCoefficients, GaleQuarticHeight.discriminantCoefficients,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat]
  ring

private def κCode (u : Fin 13 → Expr n 1) : Expr n 2 :=
  (u 0).mul (u 0)+(u 0).mul (u 1)+(u 1).mul (u 1)-
    (u 2).mul (u 2)-(u 2).mul (u 3)-(u 3).mul (u 3)

private def kCode (u : Fin 13 → Expr n 1) : Expr n 2 := (4:ℤ) • κCode u

private def matchingFactorCode (u : Fin 13 → Expr n 1) : Expr n 1 := (-2:ℤ) • (u 0+u 1+u 2)

private def sCode (u : Fin 13 → Expr n 1) : Expr n 2 :=
  κCode u + (3:ℤ) • ((u 0).mul (u 1)+(u 3).mul (u 2+u 3))+
    (u 4).mul (u 4)-(u 6).mul (u 6)-(u 7).mul (u 7)+(u 9).mul (u 9)

private def h₀Code (u : Fin 13 → Expr n 1) : Expr n 3 :=
  (((u 0+u 1).mul (u 0)).mul (u 1))-(((u 2).mul (u 3)).mul (u 2+u 3))

private def tCode (u : Fin 13 → Expr n 1) : Expr n 3 :=
  let a := u 0
  let b := u 1
  let c := u 2
  let d := u 3
  let term (p : Expr n 1) (i : Fin 13) := p.mul ((u i).mul (u i))
  (3:ℤ) • h₀Code u + term (a-c) 4 + term (b-d) 5 + term ((-1:ℤ) • a-b+c+d) 6 +
    term ((-1:ℤ) • a-b-d) 7 + term (a+c+d) 8 + term (b-c) 9 + term (b+c+d) 10 +
    term ((-1:ℤ) • a-b-c) 11 + term (a-d) 12

private def hCode (u : Fin 13 → Expr n 1) : Expr n 3 :=
  let det := (u 4).mul ((u 8).mul (u 12)-(u 9).mul (u 11))-
    (u 5).mul ((u 7).mul (u 12)-(u 9).mul (u 10))+(u 6).mul ((u 7).mul (u 11)-(u 8).mul (u 10))
  (4:ℤ) • det + (4:ℤ) • h₀Code u - (2:ℤ) • tCode u

private def dCode (u : Fin 13 → Expr n 1) : Expr n 4 :=
  (24:ℤ) • ((kCode u).mul (sCode u)) - (48:ℤ) • ((matchingFactorCode u).mul (tCode u))

private def eCode (u : Fin 13 → Expr n 1) : Expr n 1 := (-24:ℤ) • matchingFactorCode u

private theorem eval_kCode (u : Fin 13 → Expr n 1) (x : Fin n → R) :
    (kCode u).eval x = halfQuadratic (fun i => (u i).eval x) := by
  simp only [kCode, κCode, halfQuadratic, κ, Expr.eval_scale, Expr.eval_mul, Expr.eval_add,
    Expr.eval_sub, Int.cast_ofNat, pow_two]

private theorem eval_matchingFactorCode (u : Fin 13 → Expr n 1) (x : Fin n → R) :
    (matchingFactorCode u).eval x = matchingFactor (fun i => (u i).eval x) := by
  simp [matchingFactorCode, matchingFactor]

private theorem eval_sCode (u : Fin 13 → Expr n 1) (x : Fin n → R) :
    (sCode u).eval x = S (fun i => (u i).eval x) := by
  simp only [sCode, κCode, S, κ, Expr.eval_scale, Expr.eval_mul, Expr.eval_add, Expr.eval_sub,
    Int.cast_ofNat, pow_two]

private theorem eval_tCode (u : Fin 13 → Expr n 1) (x : Fin n → R) :
    (tCode u).eval x = T (fun i => (u i).eval x) := by
  simp [tCode, h₀Code, T, pow_two]

private theorem eval_hCode (u : Fin 13 → Expr n 1) (x : Fin n → R) :
    (hCode u).eval x = height (fun i => (u i).eval x) := by
  simp [hCode, h₀Code, height, eval_tCode]

private theorem eval_dCode (u : Fin 13 → Expr n 1) (x : Fin n → R) :
    (dCode u).eval x = middle (fun i => (u i).eval x) := by
  simp only [dCode, middle, Expr.eval_scale, Expr.eval_mul, Expr.eval_sub, Int.cast_ofNat,
    eval_kCode, eval_matchingFactorCode, eval_sCode, eval_tCode]
  ring

private theorem eval_eCode (u : Fin 13 → Expr n 1) (x : Fin n → R) :
    (eCode u).eval x = leading (fun i => (u i).eval x) := by
  simp [eCode, leading, eval_matchingFactorCode]

/-- The numerator circuit uses linear Fourier parameters and their extended matching scores. -/
def numeratorCode (u : Fin 13 → Expr n 1) (m : Fin 105 → Expr n 1) : Expr n 10 :=
  let a := coefficient0 (rectangleCode m)
  let b := coefficient1 (rectangleCode m) (slopeCode m)
  let h := hCode u
  let h₂ := h.mul h
  (kCode u).mul a + h.mul b + h₂.mul (dCode u) + (h₂.mul h).mul (eCode u)

theorem eval_numeratorCode (u : Fin 13 → Expr n 1) (m : Fin 105 → Expr n 1) (x : Fin n → R)
    (hm : ∀ j, (m j).eval x = extend (chart (fun i => (u i).eval x)) j) :
    (numeratorCode u m).eval x = chartNumerator (fun i => (u i).eval x) := by
  let v := fun i => (u i).eval x
  have hv : (fun j => (slopeCode m j).eval x) = slopes (v 0) (v 1) (v 2) (v 3) := by
    funext j
    rw [eval_slope m x (chart v) hm, GaleFourierChart.actualSlope_chart]
  simp only [numeratorCode, Expr.eval_add, Expr.eval_mul, eval_kCode, eval_hCode, eval_dCode,
    eval_eCode, eval_coefficient0 (rectangleCode m) (slopes (v 0) (v 1) (v 2) (v 3)) x,
    eval_coefficient1, funext (eval_rectangle m x (chart v) hm), hv, v, chartNumerator,
    chartCoefficient, pow_succ, pow_zero, one_mul]

private theorem mass_add (a b : Expr n d) : (a+b).mass = a.mass+b.mass := rfl

private theorem mass_sub (a b : Expr n d) : (a-b).mass = a.mass+b.mass := by
  change a.mass+1*b.mass = a.mass+b.mass
  rw [one_mul]

private theorem mass_scale (z : ℤ) (a : Expr n d) : (z • a).mass = z.natAbs*a.mass := rfl

private theorem mass_mul {e : ℕ} (a : Expr n d) (b : Expr n e) :
    (a.mul b).mass = a.mass*b.mass := rfl

private theorem mass_list (l : List (Expr n d)) : l.sum.mass = (l.map Expr.mass).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, mass_add, ih]

private theorem mass_sumCode {k : ℕ} (f : Fin k → Expr n d) :
    (sumCode f).mass = ((List.finRange k).map fun i => (f i).mass).sum := by
  simp only [sumCode, mass_list, List.map_map, Function.comp_def]

/-- Only the masses of the linear inputs affect the coefficient mass of the numerator circuit. -/
theorem numeratorCode_mass_congr {n' : ℕ} (u : Fin 13 → Expr n 1) (u' : Fin 13 → Expr n' 1)
    (m : Fin 105 → Expr n 1) (m' : Fin 105 → Expr n' 1)
    (hu : ∀ i, (u i).mass = (u' i).mass) (hm : ∀ i, (m i).mass = (m' i).mass) :
    (numeratorCode u m).mass = (numeratorCode u' m').mass := by
  have hs (i : Fin 35) : (slopeCode m i).mass = (slopeCode m' i).mass := by
    unfold slopeCode
    split <;> simp [hm, Expr.mass]
  simp only [numeratorCode, coefficient0, coefficient1, term0, term1, rectangleCode, kCode, κCode,
    sCode, tCode, h₀Code, hCode, dCode, eCode, matchingFactorCode, mass_add, mass_sub, mass_scale,
    mass_mul, mass_sumCode, Function.comp_apply, hs, hu, hm]

/-- The elementary bound on each quadratic matching minor. -/
def rectangleMass (m : Fin 105 → ℕ) (i : Fin 35) : ℕ :=
  m (cells i 1)*m (cells i 2)+m (cells i 0)*m (cells i 3)

def slopeMass (m : Fin 105 → ℕ) (i : Fin 35) : ℕ :=
  if active i then m (cells i 0) else 0

/-- Once the rectangle masses are available, only these and the parameter masses are needed. -/
def numeratorMassOfRectangles (u : Fin 13 → ℕ) (r v : Fin 35 → ℕ) : ℕ :=
  let pair (j : Fin 48) (i k : Fin 6) := r (termIndices j i)*r (termIndices j k)
  let mixed (j : Fin 48) (i k : Fin 6) :=
    r (termIndices j i)*v (termIndices j k)+v (termIndices j i)*r (termIndices j k)
  let A := ((List.finRange 48).map fun j =>
    let b := pair j 2 3
    let c := pair j 4 5
    (termSign j).natAbs*((pair j 0 1+b+c)^2+4*(b*c))).sum
  let B := ((List.finRange 48).map fun j =>
    let b := pair j 2 3
    let c := pair j 4 5
    let y := mixed j 2 3
    let z := mixed j 4 5
    (termSign j).natAbs*(2*((pair j 0 1+b+c)*(mixed j 0 1+y+z))+4*(b*z+y*c))).sum
  let a := u 0
  let b := u 1
  let c := u 2
  let d := u 3
  let κ₀ := a^2+a*b+b^2+c^2+c*d+d^2
  let k := 4*κ₀
  let ell := 2*(a+b+c)
  let s := κ₀+3*(a*b+d*(c+d))+u 4^2+u 6^2+u 7^2+u 9^2
  let h₀ := (a+b)*a*b+c*d*(c+d)
  let t := 3*h₀+(a+c)*u 4^2+(b+d)*u 5^2+(a+b+c+d)*u 6^2+
    (a+b+d)*u 7^2+(a+c+d)*u 8^2+(b+c)*u 9^2+(b+c+d)*u 10^2+(a+b+c)*u 11^2+(a+d)*u 12^2
  let det := u 4*(u 8*u 12+u 9*u 11)+u 5*(u 7*u 12+u 9*u 10)+u 6*(u 7*u 11+u 8*u 10)
  let h := 4*det+4*h₀+2*t
  k*A+h*B+h^2*(24*(k*s)+48*(ell*t))+h^3*(24*ell)

/-- The coefficient mass is computed from the linear rows using small natural numbers. -/
def numeratorMass (u : Fin 13 → ℕ) (m : Fin 105 → ℕ) : ℕ :=
  numeratorMassOfRectangles u (rectangleMass m) (slopeMass m)

set_option maxRecDepth 12000 in
theorem mass_numeratorCode (u : Fin 13 → Expr n 1) (m : Fin 105 → Expr n 1) :
    (numeratorCode u m).mass = numeratorMass (fun i => (u i).mass) (fun i => (m i).mass) := by
  have hs (i : Fin 35) : (slopeCode m i).mass = if active i then (m (cells i 0)).mass else 0 := by
    unfold slopeCode
    split <;> rfl
  simp only [numeratorMass, numeratorMassOfRectangles, rectangleMass, slopeMass, numeratorCode,
    coefficient0, coefficient1, term0, term1, rectangleCode, kCode, κCode, sCode, tCode, h₀Code,
    hCode, dCode, eCode, matchingFactorCode, mass_add, mass_sub, mass_scale, mass_mul, mass_sumCode,
    Function.comp_apply, hs, pow_succ, pow_zero, one_mul,
    show (-1:ℤ).natAbs=1 by rfl, show (-2:ℤ).natAbs=2 by rfl, show (-24:ℤ).natAbs=24 by rfl,
    show (2:ℤ).natAbs=2 by rfl, show (3:ℤ).natAbs=3 by rfl, show (4:ℤ).natAbs=4 by rfl,
    show (24:ℤ).natAbs=24 by rfl, show (48:ℤ).natAbs=48 by rfl]

end OMA.MDO4.GaleNumeratorSection
