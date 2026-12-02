import MDO4.CFFQuartic

/-! An unnormalized three-fold Hadamard transform in eight signed tensor slots. -/
namespace OMA.MDO4.CFFSpin

open CFFQuartic (phi delta first second)

noncomputable section

set_option maxRecDepth 22000 in
set_option maxHeartbeats 36000000 in
/-- The CFF inequality for two spin inputs of equal squared norm. -/
theorem bound (a b c d t u v w : ℝ) (h : a^2+b^2+c^2+d^2 = t^2+u^2+v^2+w^2) :
    let y := |a*t+b*u+c*v+d*w|
    let F := |a*b-c*d+t*u-v*w|
    let H := |a*c-b*d+t*v-u*w|
    2*phi a b c d t u v w ≤ y^2+2*y*(F+H)+2*F*H := by
  intro y F H
  let a' := a-b-c-d+t-u-v-w
  let b' := -a+b-c-d-t+u-v-w
  let c' := -a-b+c-d-t-u+v-w
  let d' := -a-b-c+d-t-u-v+w
  let t' := a-b-c-d-t+u+v+w
  let u' := -a+b-c-d+t-u+v+w
  let v' := -a-b+c-d+t+u-v+w
  let w' := -a-b-c+d+t+u+v-w
  let B := a*t+b*u+c*v+d*w
  let X := a*b-c*d+t*u-v*w
  let Y := a*c-b*d+t*v-u*w
  have hD : delta a b c d t u v w = 0 := by unfold delta; linarith only [h]
  have hB : delta a' b' c' d' t' u' v' w' = 8*B := by
    dsimp only [a',b',c',d',t',u',v',w',delta,B]
    ring
  have hX : first a' b' c' d' t' u' v' w' = -(8*X) := by
    dsimp only [a',b',c',d',t',u',v',w',first,X]
    ring
  have hY : second a' b' c' d' t' u' v' w' = -(8*Y) := by
    dsimp only [a',b',c',d',t',u',v',w',second,Y]
    ring
  have hΦ : 2*phi a' b' c' d' t' u' v' w' + (8*delta a b c d t u v w)^2 =
      64*(2*phi a b c d t u v w+B^2) := by
    dsimp only [a',b',c',d',t',u',v',w',phi,delta,B]
    ring
  have hquartic := CFFQuartic.quartic a' b' c' d' t' u' v' w'
  rw [hB,hX,hY] at hquartic
  simp only [abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 8)] at hquartic
  rw [hD, mul_zero, zero_pow (by decide), add_zero, ← sq_abs B] at hΦ
  change phi a' b' c' d' t' u' v' w' ≤ (8*F+8*y)*(8*H+8*y) at hquartic
  change 2*phi a' b' c' d' t' u' v' w' = 64*(2*phi a b c d t u v w+y^2) at hΦ
  nlinarith only [hquartic,hΦ]

end

end OMA.MDO4.CFFSpin
