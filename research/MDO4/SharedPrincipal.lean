import MDO4.PrincipalCharts

/-! Three principal chambers in descending coefficient order for the shared singleton. -/
namespace OMA.MDO4.SharedPrincipal

inductive Shape
  | large | smallOne | smallTwo
  deriving DecidableEq

noncomputable def point (shape : Shape) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let x := z 0
  let y := z 1
  let w := z 2
  let den := 1+x+y+w
  match shape with
  | .large => ![1+x,(y+w)/((1+x)*(1+y+2*w)),w/((1+x)*(1+y+2*w))]
  | .smallOne => ![(x+y+w)/den,(y+w/2)/den,(w/2)/den]
  | .smallTwo => ![(x+y+2*w/3)/den,(x+y/2+2*w/3)/den,(y/2+2*w/3)/den]

private theorem simplex_den {x y z S : ℝ} (h : x+y+z=S) (hS : S<1) :
    1+x/(1-S)+y/(1-S)+z/(1-S)=1/(1-S) := by
  field_simp [(sub_pos.mpr hS).ne']
  linarith only [h]

theorem cover (a b c : ℝ) (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (hstar : a*(b+c) < 1) (hsum : a < 1 → a+b+c < 2) :
    ∃ shape z, (∀ i, 0 ≤ z i) ∧ 0 < z 2 ∧ point shape z = ![a,b,c] := by
  have ha : 0 < a := hc.trans_le (hcb.trans hba)
  by_cases large : 1 ≤ a
  · let u := 1-a*(b+c)
    have hu : 0 < u := sub_pos.mpr hstar
    let y := a*(b-c)/u
    let w := a*c/u
    have hy : 0 ≤ y := div_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hcb)) hu.le
    have hw : 0 < w := div_pos (mul_pos ha hc) hu
    have den : (1+(a-1))*(1+y+2*w)=a/u := by
      dsimp only [y,w]
      field_simp [hu.ne']
      dsimp only [u]
      ring
    refine ⟨.large,![a-1,y,w],?_,hw,?_⟩
    · intro i
      fin_cases i <;> first | exact sub_nonneg.mpr large | exact hy | exact hw.le
    · funext i
      fin_cases i
      · change 1+(a-1)=a
        ring
      · change (y+w)/((1+(a-1))*(1+y+2*w))=b
        rw [den]
        dsimp only [y,w]
        field_simp [hu.ne',ha.ne']
        ring
      · change w/((1+(a-1))*(1+y+2*w))=c
        rw [den]
        dsimp only [w]
        field_simp [hu.ne',ha.ne']
  have small : a<1 := lt_of_not_ge large
  by_cases first : b+c ≤ a
  · let x := a-b-c
    let y := b-c
    let w := 2*c
    have hx : 0 ≤ x := by dsimp only [x]; linarith only [first]
    have hy : 0 ≤ y := sub_nonneg.mpr hcb
    have hw : 0 < w := by dsimp only [w]; positivity
    have hu := sub_pos.mpr small
    have den := simplex_den (show x+y+w=a by dsimp only [x,y,w]; ring) small
    refine ⟨.smallOne,![x/(1-a),y/(1-a),w/(1-a)],?_,div_pos hw hu,?_⟩
    · intro i
      fin_cases i <;> exact div_nonneg (by first | assumption | exact hw.le) hu.le
    · funext i
      fin_cases i <;> change _/(1+x/(1-a)+y/(1-a)+w/(1-a))=_ <;> rw [den]
      all_goals
        dsimp [point,x,y,w]
        field_simp [hu.ne']
        all_goals ring
  · let S := (a+b+c)/2
    let x := b-c
    let y := 2*(a-b)
    let w := 3*(b+c-a)/2
    have hx : 0 ≤ x := sub_nonneg.mpr hcb
    have hy : 0 ≤ y := mul_nonneg (by norm_num) (sub_nonneg.mpr hba)
    have hw : 0 < w := by dsimp only [w]; linarith only [lt_of_not_ge first]
    have hS : S < 1 := by dsimp only [S]; linarith only [hsum small]
    have hu := sub_pos.mpr hS
    have den := simplex_den (show x+y+w=S by dsimp only [x,y,w,S]; ring) hS
    refine ⟨.smallTwo,![x/(1-S),y/(1-S),w/(1-S)],?_,div_pos hw hu,?_⟩
    · intro i
      fin_cases i <;> exact div_nonneg (by first | assumption | exact hw.le) hu.le
    · funext i
      fin_cases i <;> change _/(1+x/(1-S)+y/(1-S)+w/(1-S))=_ <;> rw [den]
      all_goals
        dsimp [point,x,y,w]
        field_simp [hu.ne']
        ring

end OMA.MDO4.SharedPrincipal
