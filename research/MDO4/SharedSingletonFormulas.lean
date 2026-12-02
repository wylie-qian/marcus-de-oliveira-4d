import MDO4.RationalSectionExpression
import MDO4.SharedSingletonTail
import MDO4.SharedParameterSupport

/-! Arithmetic formulas for the four-parameter charts and their two crossed amplitudes. -/
namespace OMA.MDO4.SharedSingletonFormulas

open RationalSectionExpression (Fraction)
open SharedSingletonCoordinates (Order Parameters sortedPoint index upper lower)
open SharedPrincipal (Shape point)
open SharedReciprocal (Branch)
open SharedSingletonTail (amplitudes singleton amplitudeD amplitudeE)
open SharedParameterSupport (joined)

private abbrev F := Fraction 4

def sorted (sh : Shape) : Fin 3 → F :=
  let x := Fraction.var 0
  let y := Fraction.var 1
  let w := Fraction.var 2
  let den := 1+x+y+w
  match sh with
  | .large => ![1+x,(y+w)/((1+x)*(1+y+2*w)),w/((1+x)*(1+y+2*w))]
  | .smallOne => ![(x+y+w)/den,(y+w/2)/den,(w/2)/den]
  | .smallTwo => ![(x+y+2*w/3)/den,(x+y/2+2*w/3)/den,(y/2+2*w/3)/den]

def formulas (o : Order) (sh : Shape) (b : Branch) : Fin 6 → F :=
  let a := sorted sh (index o 0)
  let b' := sorted sh (index o 1)
  let c := sorted sh (index o 2)
  let r := Fraction.var 3
  let k := a/(1-a*(b'+c))
  let l := c/(1-c*(a+b'))
  match b with
  | .low => ![a,b',c,1/(k+r),1,1]
  | .middle => ![a,b',c,(1+r)/(l+k*r),1,(1+r)/(k-l)]
  | .high => ![a,b',c,(1+r)/l,(1+r)/(l*r),(1+r)/(k-l+k*r)]

private theorem sorted_rep (sh : Shape) (y z : Fin 3 → ℝ) (hy : ∀ i, 0 ≤ y i) (i : Fin 3) :
    (sorted sh i).Represents (joined y z) (point sh y i) := by
  have h₀ : (Fraction.var 0).Represents (joined y z) (y 0) := Fraction.represents_var _ _
  have h₁ : (Fraction.var 1).Represents (joined y z) (y 1) := Fraction.represents_var _ _
  have h₂ : (Fraction.var 2).Represents (joined y z) (y 2) := Fraction.represents_var _ _
  have hy₀ := hy 0
  have hy₁ := hy 1
  have hy₂ := hy 2
  have one : (1 : F).Represents (joined y z) (1 : ℝ) := by
    simpa only [Nat.cast_one] using Fraction.represents_nat 1 (joined y z)
  cases sh <;> fin_cases i <;> dsimp only [sorted,point] <;>
    repeat' first | assumption | apply Fraction.represents_nat | apply Fraction.Represents.add |
      apply Fraction.Represents.mul | apply Fraction.Represents.div | positivity

private theorem involution (o : Order) (i : Fin 3) : index o (index o i) = i := by
  cases o <;> fin_cases i <;> rfl

/-- The denominator of each unreduced formula is nonzero on its genuine chamber. -/
theorem represents {o sh b x y z} (h : Parameters o sh b x y z) (hx : ∀ i, 0 < x i) (i : Fin 6) :
    (formulas o sh b i).Represents (joined y z) (amplitudes b x (z 0) i) := by
  have p (j : Fin 3) : (sorted sh (index o j)).Represents (joined y z) (x (SharedSingletonBudget.main j)) := by
    have hp := sorted_rep sh y z h.principalNonneg (index o j)
    rw [h.principal] at hp
    simpa only [sortedPoint,Function.comp_apply,involution] using hp
  have ha : (sorted sh (index o 0)).Represents (joined y z) (x 0) := p 0
  have hb : (sorted sh (index o 1)).Represents (joined y z) (x 1) := p 1
  have hc : (sorted sh (index o 2)).Represents (joined y z) (x 2) := p 2
  have one : (1 : F).Represents (joined y z) (1 : ℝ) := by
    simpa only [Nat.cast_one] using Fraction.represents_nat 1 (joined y z)
  have hK : (sorted sh (index o 0)/(1-sorted sh (index o 0)*(sorted sh (index o 1)+sorted sh (index o 2)))).Represents
      (joined y z) (upper x) := ha.div (one.sub (ha.mul (hb.add hc))) h.upperSlack.ne'
  have hL : (sorted sh (index o 2)/(1-sorted sh (index o 2)*(sorted sh (index o 0)+sorted sh (index o 1)))).Represents
      (joined y z) (lower x) := hc.div (one.sub (hc.mul (ha.add hb))) h.lowerSlack.ne'
  have hr : (Fraction.var 3).Represents (joined y z) (z 0) := Fraction.represents_var _ _
  have hk : 0 < upper x := div_pos (hx 0) h.upperSlack
  have hl : 0 < lower x := div_pos (hx 2) h.lowerSlack
  have hz := h.reciprocalNonneg 0
  have hs := (SharedSingletonTail.scalar hk hl (hx 3) h.reciprocalNonneg h.reciprocal).1
  cases b with
  | low =>
    have hy := one.div (hK.add hr) (add_pos_of_pos_of_nonneg hk hz).ne'
    change x 3 = 1/(upper x+z 0) at hs
    rw [← hs] at hy
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hy | exact one
  | middle =>
    have hg := h.reciprocal.1
    have hy := (one.add hr).div (hL.add (hK.mul hr))
      (add_pos_of_pos_of_nonneg hl (mul_nonneg hk.le hz)).ne'
    have he := (one.add hr).div (hK.sub hL) hg.ne'
    change x 3 = (1+z 0)/(lower x+upper x*z 0) at hs
    rw [← hs] at hy
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hy | exact one | exact he
  | high =>
    have hr₀ := h.reciprocal.1
    have hg := h.reciprocal.2.1
    have hy := (one.add hr).div hL hl.ne'
    have hd := (one.add hr).div (hL.mul hr) (mul_pos hl hr₀).ne'
    have he := (one.add hr).div ((hK.sub hL).add (hK.mul hr)) hg.ne'
    change x 3 = (1+z 0)/(lower x) at hs
    rw [← hs] at hy
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hy | exact hd | exact he

end OMA.MDO4.SharedSingletonFormulas
