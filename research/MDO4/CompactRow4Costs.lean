import MDO4.CompactRow4Core
import MDO4.CompactRow4Projection

/-! True matrix inequalities in the sum and product coordinates of section 4. -/
namespace OMA.MDO4.CompactRow4Costs

open scoped BigOperators Matrix
open SectionExpression (Expr)
open FiveChamberCertificate (constant coordinate sub constant_value coordinate_value sub_value)
open FiveChamberCosts (crossed joint)
open FiveFractionalBudget (spectralDff)

inductive Chamber
  | small
  | otherLarge
  | pivotLarge
  deriving DecidableEq

def Chamber.upper : Chamber → Bool
  | .pivotLarge => true
  | _ => false

def Chamber.admits (r : Chamber) (x : Fin 6 → ℝ) : Prop :=
  match r with
  | .small => x 2 < 1 ∧ x 0 < 1 ∧ x 1 < 1
  | .otherLarge => x 2 < 1 ∧ (1 ≤ x 0 ∨ 1 ≤ x 1)
  | .pivotLarge => 1 ≤ x 2

theorem Chamber.interval (r : Chamber) (x : Fin 6 → ℝ) (h : r.admits x) :
    if r.upper then 1 ≤ x 2 else x 2 < 1 := by
  cases r
  · exact h.1
  · exact h.1
  · exact h

def raw (x : Fin 6 → ℝ) : Fin 6 → ℝ := ![x 2,x 0+x 1,x 0*x 1,x 3,x 4,x 5]

private theorem raw_coordinates (x : Fin 6 → ℝ) :
    ((∀ i, 0 ≤ x i) → ∀ i, 0 ≤ raw x i) ∧
    raw x 0=x 2 ∧ raw x 1=x 0+x 1 ∧ raw x 2=x 0*x 1 ∧
    raw x 3=x 3 ∧ raw x 4=x 4 ∧ raw x 5=x 5 := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro hx i
  fin_cases i
  · exact hx 2
  · exact add_nonneg (hx 0) (hx 1)
  · exact mul_nonneg (hx 0) (hx 1)
  · exact hx 3
  · exact hx 4
  · exact hx 5

theorem raw_nonneg {x : Fin 6 → ℝ} (hx : ∀ i, 0 ≤ x i) : ∀ i, 0 ≤ raw x i :=
  (raw_coordinates x).1 hx

local instance : Add (Expr 6) := ⟨Expr.add⟩
local instance : Mul (Expr 6) := ⟨Expr.mul⟩
local instance : Sub (Expr 6) := ⟨sub⟩

private theorem evaluations (x : Fin 6 → ℝ) :
    (∀ q r : Expr 6, (q-r).value x=q.value x-r.value x) ∧
    (∀ q r : Expr 6, (q+r).value x=q.value x+r.value x) ∧
    (∀ q r : Expr 6, (q*r).value x=q.value x*r.value x) :=
  ⟨fun q r => sub_value q r x,fun _ _ => rfl,fun _ _ => rfl⟩

def slack : Expr 6 := constant 1-coordinate 0*coordinate 1

theorem slack_value (z : Fin 6 → ℝ) : slack.value z = 1-z 0*z 1 := by
  obtain ⟨eval_sub,_,eval_mul⟩ := evaluations z
  simp only [slack,eval_sub,eval_mul,constant_value,coordinate_value,Int.cast_one]

private def crossExpr (a f g : Expr 6) : Expr 6 :=
  (slack+f)*(slack+g)+a*(slack*slack-f*g)

private def spectralExpr (a f g : Expr 6) : Expr 6 :=
  (a*a+a+constant 1)*slack*(f+g)+(constant 1+a)*slack*slack+
    (constant 1+a-constant 2*a*a)*f*g

private def guarded (r mode : Chamber) (e : Expr 6) : Expr 6 := if r=mode then e else constant 0

private theorem guarded_sign (r mode : Chamber) (e : Expr 6) (z : Fin 6 → ℝ)
    (h : r=mode → 0 ≤ e.value z) : 0 ≤ (guarded r mode e).value z := by
  by_cases he : r=mode
  · simpa only [guarded,if_pos he] using h he
  · simp [guarded,he]

inductive Factor
  | slack | joint | mix | pair | starSum | starProduct | discriminant | productGap
  | smallSum | smallProduct | smallCap | largeSum | largeProduct | largePair
  | sumCap | productCap | tightProduct | tightSum
  | crossed | spectral | shifted | shiftedSpectral

def factor (r : Chamber) (k : Factor) : Expr 6 :=
  let a := coordinate 0
  let s := coordinate 1
  let p := coordinate 2
  let y := coordinate 3
  let f := coordinate 4
  let g := coordinate 5
  let one := constant 1
  let two := constant 2
  let four := constant 4
  match k with
  | .slack => slack
  | .joint => slack*(y+f)-a*y*f
  | .mix => slack+(two*a-one)*p
  | .pair => one-p
  | .starSum => two-a*s-two*p
  | .starProduct => one-a*s+a*a*p-two*p+a*s*p+p*p
  | .discriminant => s*s-four*p
  | .productGap => s*s-p
  | .smallSum => guarded r .small (two-a-s)
  | .smallProduct => guarded r .small (one-s+p)
  | .smallCap => guarded r .small (two-s)
  | .largeSum => guarded r .otherLarge (s-one)
  | .largeProduct => guarded r .otherLarge (s-one-p)
  | .largePair => guarded r .otherLarge (slack-(one-a)*p)
  | .sumCap => guarded r .pivotLarge (one-s)
  | .productCap => guarded r .pivotLarge (one-four*p)
  | .tightProduct => one-four*a*a*p
  | .tightSum => s-four*a*p
  | .crossed => crossExpr a f g
  | .spectral => spectralExpr a f g
  | .shifted => crossExpr a f (g+y)
  | .shiftedSpectral => spectralExpr a f (g+y)

private theorem mix_value (r : Chamber) (x : Fin 6 → ℝ) :
    (factor r .mix).value (raw x) = 1-x 2*(x 0+x 1)+(2*x 2-1)*(x 0*x 1) := by
  obtain ⟨eval_sub,eval_add,eval_mul⟩ := evaluations (raw x)
  obtain ⟨_,raw_zero,raw_one,raw_two,_,_,_⟩ := raw_coordinates x
  simp only [factor,slack_value,eval_add,eval_mul,eval_sub,coordinate_value,constant_value,
    Int.cast_one,Int.cast_ofNat,raw_zero,raw_one,raw_two]

theorem mix_pos (r : Chamber) (x : Fin 6 → ℝ) (h : CompactRow4Projection.Facts x) :
    0 < (factor r .mix).value (raw x) := by
  rw [mix_value]
  nlinarith only [h.mixed]

private theorem clear_cross (a f g u : ℝ) (hu : 0 < u) :
    (u+f)*(u+g)+a*(u*u-f*g) = u^2 * crossed a (f/u) (g/u) := by
  unfold crossed
  field_simp [hu.ne']

private theorem clear_spectral (a f g u : ℝ) (hu : 0 < u) :
    (a*a+a+1)*u*(f+g)+(1+a)*u*u+(1+a-2*a*a)*f*g = u^2 * spectralDff a (f/u) (g/u) := by
  unfold spectralDff
  field_simp [hu.ne']
  ring

theorem factor_nonneg (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (h : CompactRow4Projection.Facts x)
    (r : Chamber) (hr : r.admits x) (k : Factor) : 0 ≤ (factor r k).value (raw x) := by
  have hB := h.firstStar
  have hC' := h.secondStar
  have hsmall := h.smallSum
  let a := x 2
  let b := x 0
  let c := x 1
  let u := 1-a*(b+c)
  have hu' : 0 < u := h.slack
  have ha : 0 ≤ a := hx 2
  have hb' : 0 ≤ b := hx 0
  have hc : 0 ≤ c := hx 1
  have hS : 0 ≤ b+c := add_nonneg hb' hc
  have hP : 0 ≤ b*c := mul_nonneg hb' hc
  have hdisc : 0 ≤ (b+c)^2-4*(b*c) := by nlinarith only [sq_nonneg (b-c)]
  have has : a*(b+c) < 1 := sub_pos.mp hu'
  have hTight : 4*(a*(b*c)) ≤ b+c := by
    nlinarith only [mul_le_mul_of_nonneg_left (sub_nonneg.mp hdisc) ha,
      mul_le_mul_of_nonneg_right has.le hS]
  have hprod : b*c < 1 := by nlinarith only [hB,mul_nonneg hb' ha]
  have hSum : 0 ≤ (1-b*(a+c))+(1-c*(a+b)) := add_nonneg (sub_nonneg.mpr hB.le) (sub_nonneg.mpr hC'.le)
  have hD := h.dff
  change FiveDFFCosts.Signs ![a,0,x 3/u,x 4/u,x 5/u] at hD
  obtain ⟨eval_sub,eval_add,eval_mul⟩ := evaluations (raw x)
  obtain ⟨_,raw_zero,raw_one,raw_two,raw_three,raw_four,raw_five⟩ := raw_coordinates x
  cases k <;> simp only [factor,slack,eval_add,eval_mul,eval_sub,coordinate_value,constant_value,
    Int.cast_one,Int.cast_ofNat,raw_zero,raw_one,raw_two,raw_three,raw_four]
  · exact hu'.le
  · have hj : 0 ≤ x 3/u+x 4/u-a*(x 3/u)*(x 4/u) := hD.joint_nonneg
    have he : u*(x 3+x 4)-a*x 3*x 4 = u^2*(x 3/u+x 4/u-a*(x 3/u)*(x 4/u)) := by
      field_simp [hu'.ne']
    change 0 ≤ u*(x 3+x 4)-a*x 3*x 4
    exact he.symm ▸ mul_nonneg (sq_nonneg u) hj
  · simpa only [mix_value] using (mix_pos r x h).le
  · exact sub_nonneg.mpr hprod.le
  · change 0 ≤ 2-a*(b+c)-2*(b*c)
    linarith only [hSum]
  · change 0 ≤ 1-a*(b+c)+a*a*(b*c)-2*(b*c)+a*(b+c)*(b*c)+(b*c)*(b*c)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hB.le) (sub_nonneg.mpr hC'.le)]
  · change 0 ≤ (b+c)*(b+c)-4*(b*c)
    nlinarith only [hdisc]
  · change 0 ≤ (b+c)*(b+c)-(b*c)
    nlinarith only [hdisc,hP]
  · apply guarded_sign
    intro hr'
    have hs := hr' ▸ hr
    simpa only [eval_sub,constant_value,Int.cast_ofNat,coordinate_value,raw_zero,raw_one] using!
      (show 0 ≤ 2-a-(b+c) by linarith only [hsmall hs.1 hs.2.1 hs.2.2])
  · apply guarded_sign
    intro hr'
    have hs := hr' ▸ hr
    simpa only [eval_add,eval_sub,constant_value,Int.cast_one,coordinate_value,raw_one,raw_two] using!
      (show 0 ≤ 1-(b+c)+b*c by nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2.1.le) (sub_nonneg.mpr hs.2.2.le)])
  · apply guarded_sign
    intro hr'
    have hs := hr' ▸ hr
    simp only [eval_sub,constant_value,Int.cast_ofNat,coordinate_value,raw_one]
    linarith only [hs.2.1,hs.2.2]
  · apply guarded_sign
    intro hr'
    have hs := hr' ▸ hr
    simp only [eval_sub,constant_value,Int.cast_one,coordinate_value,raw_one]
    rcases hs.2 with hl | hl <;> linarith only [ha,hb',hc,hl]
  · apply guarded_sign
    intro hr'
    have hs := hr' ▸ hr
    simp only [eval_sub,constant_value,Int.cast_one,coordinate_value,raw_one,raw_two]
    rcases hs.2 with hl | hl
    · have hp : c ≤ 1 := by nlinarith only [hprod, mul_nonneg (sub_nonneg.mpr hl) hc]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hp)]
    · have hp : b ≤ 1 := by nlinarith only [hprod, mul_nonneg (sub_nonneg.mpr hl) hb']
      nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hp)]
  · apply guarded_sign
    intro hr'
    have hs := hr' ▸ hr
    simp only [eval_mul,eval_sub,constant_value,Int.cast_one,coordinate_value,raw_zero,raw_one,raw_two]
    rcases hs.2 with hl | hl
    · nlinarith only [hB, mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) hc) ha]
    · nlinarith only [hC', mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) hb') ha]
  · apply guarded_sign
    intro hr'
    have hs := hr' ▸ hr
    simp only [eval_sub,constant_value,Int.cast_one,coordinate_value,raw_one]
    nlinarith only [has,mul_nonneg (sub_nonneg.mpr hs) hS]
  · apply guarded_sign
    intro hr'
    have hs := hr' ▸ hr
    simp only [eval_sub,eval_mul,constant_value,Int.cast_one,Int.cast_ofNat,coordinate_value,raw_two]
    have hLt : b+c ≤ 1 := by nlinarith only [has,mul_nonneg (sub_nonneg.mpr hs) hS]
    nlinarith only [hdisc,mul_nonneg (sub_nonneg.mpr hLt) (add_nonneg hS zero_le_one)]
  · change 0 ≤ 1-4*a*a*(b*c)
    nlinarith only [has, mul_le_mul_of_nonneg_left hTight ha]
  · nlinarith only [hTight]
  · simp only [crossExpr, slack, eval_add,eval_mul,eval_sub,coordinate_value,constant_value,Int.cast_one,
      raw_zero,raw_one,raw_four,raw_five]
    rw [show 1-x 2*(x 0+x 1) = u from rfl,clear_cross _ _ _ u hu']
    exact mul_nonneg (sq_nonneg u) hD.crossed_pos.le
  · simp only [spectralExpr, slack, eval_add,eval_mul,eval_sub,coordinate_value,constant_value,Int.cast_one,Int.cast_ofNat,
      raw_zero,raw_one,raw_four,raw_five]
    rw [show 1-x 2*(x 0+x 1) = u from rfl,clear_spectral _ _ _ u hu']
    exact mul_nonneg (sq_nonneg u) hD.spectral_pos.le
  · simp only [crossExpr, slack, eval_add,eval_mul,eval_sub,coordinate_value,constant_value,Int.cast_one,
      raw_zero,raw_one,raw_three,raw_four,raw_five]
    rw [show 1-x 2*(x 0+x 1) = u from rfl,clear_cross _ _ _ u hu',add_div]
    exact mul_nonneg (sq_nonneg u) hD.shifted_pos.le
  · simp only [spectralExpr, slack, eval_add,eval_mul,eval_sub,coordinate_value,constant_value,Int.cast_one,Int.cast_ofNat,
      raw_zero,raw_one,raw_three,raw_four,raw_five]
    rw [show 1-x 2*(x 0+x 1) = u from rfl,clear_spectral _ _ _ u hu',add_div]
    exact mul_nonneg (sq_nonneg u) hD.shifted_spectral_pos.le

end OMA.MDO4.CompactRow4Costs
