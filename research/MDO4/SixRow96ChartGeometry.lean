import MDO4.SixRow96Packed
import MDO4.FiveChamberCosts

/-! The five exact positive-parameter charts in the three singleton products. -/
namespace OMA.MDO4.SixRow96ChartGeometry

open scoped Matrix
open LaurentSection (Represents)
open SixRow96Packed (chart represents_of_tables)
open SixRow96ChartsData (numerator denominator)
open SectionPolynomial (value)

abbrev Vec := Fin 6 → ℝ

def cap (a b d : ℝ) : ℝ := (1+a)*(1+b)+d*(1-a*b)

def Capped (x : Vec) : Prop :=
  0 < cap (x 1) (x 2) (x 3) ∧ 0 < cap (x 0) (x 1) (x 4) ∧ 0 < cap (x 0) (x 2) (x 5)

def Generic (x : Vec) : Prop := ∀ i j : Fin 3, i ≠ j →
  x (Fin.castAdd 3 i) ≠ 1 ∧ x (Fin.castAdd 3 i) ≠ x (Fin.castAdd 3 j) ∧
    x (Fin.castAdd 3 i)*x (Fin.castAdd 3 j) ≠ 1

private def ratios (i : Fin 5) (z : Vec) : Fin 6 → ℝ × ℝ :=
  let A := z 0
  let B := z 1
  let C := z 2
  let D := z 3
  let E := z 4
  let F := z 5
  let a := 1+A
  let bn := 1+a^2*B
  let bd := a*(1+B)
  let cn := bn+a*C*bd
  let cd := a*bn*(1+C)
  let en := (1+a)*(1+a*B)*E
  let ed := a*A*B*(1+E)
  let fn := (1+a)*(bn+a*C*(1+a*B))*F
  let fd := a*A*C*(1+F)
  let v := 1+B
  let u := v+A
  let p := 1+v^2*C
  let q := v*(1+C)
  (![![(A,1+A),(B,1+B),(C,1+C),(D,1),(E,1),(F,1)],
    ![(a,1),(B,bd),(C,a*(1+C)),(D,1),(E,1),(F,1)],
    ![(a,1),(bn,bd),(C,a*(1+C)),(D,1),(en,ed),(F,1)],
    ![(a,1),(bn,bd),(cn,cd),(D,1),(en,ed),(fn,fd)],
    ![(u,1),(v,1),(p,q),((1+v)*(p+q)*D,(v*p-q)*(1+D)),
      ((1+u)*(1+v)*E,(u*v-1)*(1+E)),((1+u)*(p+q)*F,(u*p-q)*(1+F))]] : Fin 5 → Fin 6 → ℝ × ℝ) i

private theorem powers_literal (a b c d e f : ℕ) :
    let p : Fin 6 → ℕ := Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d
      (Fin.cons e (Fin.cons f (Fin.elim0 : Fin 0 → ℕ))))))
    p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d ∧ p 4 = e ∧ p 5 = f := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 13000 in
set_option maxHeartbeats 0 in
private theorem numerator_value (i : Fin 5) (j : Fin 6) (z : Vec) :
    value z (numerator i j) = (ratios i z j).1 := by
  fin_cases i <;> fin_cases j <;>
    (conv_lhs => arg 2; cbv) <;>
    norm_num [ratios,value,Fin.prod_univ_six,powers_literal,Matrix.cons_val_succ',Matrix.cons_val_zero'] <;> ring

set_option maxRecDepth 13000 in
set_option maxHeartbeats 0 in
private theorem denominator_value (i : Fin 5) (j : Fin 6) (z : Vec) :
    value z (denominator i j) = (ratios i z j).2 := by
  fin_cases i <;> fin_cases j <;>
    (conv_lhs => arg 2; cbv) <;>
    norm_num [ratios,value,Fin.prod_univ_six,powers_literal,Matrix.cons_val_succ',Matrix.cons_val_zero'] <;> ring

private theorem replay (i : Fin 5) (x z : Vec) (h : ∀ j, 0 < (ratios i z j).2 ∧
    x j*(ratios i z j).2 = (ratios i z j).1) : Represents (chart i) x z :=
  represents_of_tables _ _ _ fun j => by simpa only [numerator_value,denominator_value] using h j

private theorem logistic {w : ℝ} (hw : 0 < w) (hw₁ : w < 1) :
    let s := w/(1-w)
    0 < s ∧ w*(1+s) = s := by
  have h := sub_pos.mpr hw₁
  refine ⟨div_pos hw h,?_⟩
  field_simp [h.ne']
  ring

private theorem above {a b : ℝ} (ha : 0 < a) (hb : b < a) (hab : 1 < a*b) :
    let B := (a*b-1)/(a*(a-b))
    0 < B ∧ b*(a*(1+B)) = 1+a^2*B := by
  have h := mul_pos ha (sub_pos.mpr hb)
  refine ⟨div_pos (sub_pos.mpr hab) h,?_⟩
  field_simp [ha.ne',(sub_pos.mpr hb).ne']
  ring

private theorem cap_lift {a b d : ℝ} (hd : 0 < d)
    (hab : 1 < a*b) (hcap : 0 < cap a b d) :
    let Z := d*(a*b-1)/cap a b d
    0 < Z ∧ d*((a*b-1)*(1+Z)) = (1+a)*(1+b)*Z := by
  refine ⟨div_pos (mul_pos hd (sub_pos.mpr hab)) hcap,?_⟩
  field_simp [hcap.ne']
  unfold cap
  ring

private theorem transport {d s A B a b : ℝ} (hB : B ≠ 0)
    (h : d*(B*(1+s)) = A*s) (hRatio : A*b = a*B) : d*(b*(1+s)) = a*s := by
  apply mul_right_cancel₀ hB
  calc
    _ = (d*(B*(1+s)))*b := by ring
    _ = _ := by rw [h]; linear_combination s*hRatio

private theorem cap_e_ratio (a b B : ℝ) (ha : 0 < a) (hB : 0 < B)
    (hb : b*(a*(1+B)) = 1+a^2*B) :
    ((1+a)*(1+b))*(a*(a-1)*B) = ((1+a)*(1+a*B))*(a*b-1) := by
  rw [show b = (1+a^2*B)/(a*(1+B)) from (eq_div_iff (by positivity)).2 hb]
  field_simp [ha.ne',show (1+B) ≠ 0 by positivity]
  ring

private theorem cap_f_ratio (a b c B C : ℝ) (ha : 0 < a) (hB : 0 < B) (hC : 0 < C)
    (hb : b*(a*(1+B)) = 1+a^2*B) (hc : c*(a*b*(1+C)) = b+a*C) :
    ((1+a)*(1+c))*(a*(a-1)*C) = ((1+a)*(1+a^2*B+a*C*(1+a*B)))*(a*c-1) := by
  have hb' : 0 < b := by
    rw [show b = (1+a^2*B)/(a*(1+B)) from (eq_div_iff (by positivity)).2 hb]
    positivity
  rw [show c = (b+a*C)/(a*b*(1+C)) from (eq_div_iff (by positivity)).2 hc]
  rw [show b = (1+a^2*B)/(a*(1+B)) from (eq_div_iff (by positivity)).2 hb]
  field_simp [ha.ne',show (1+B) ≠ 0 by positivity,show (1+C) ≠ 0 by positivity,
    show (1+a^2*B) ≠ 0 by positivity]
  ring

private theorem small (x : Vec) (hx : ∀ i, 0 < x i) (h : ∀ j : Fin 3, x (Fin.castAdd 3 j) < 1) :
    ∃ z, (∀ i, 0 ≤ z i) ∧ Represents (chart 0) x z := by
  let z : Vec := ![x 0/(1-x 0),x 1/(1-x 1),x 2/(1-x 2),x 3,x 4,x 5]
  obtain ⟨ha,he₀⟩ := logistic (hx 0) (h 0)
  obtain ⟨hb,he₁⟩ := logistic (hx 1) (h 1)
  obtain ⟨hc,he₂⟩ := logistic (hx 2) (h 2)
  refine ⟨z,?_,replay 0 x z ?_⟩
  · intro i
    fin_cases i <;> first | exact ha.le | exact hb.le | exact hc.le | exact (hx _).le
  · intro i
    fin_cases i
    · exact ⟨add_pos zero_lt_one ha,he₀⟩
    · exact ⟨add_pos zero_lt_one hb,he₁⟩
    · exact ⟨add_pos zero_lt_one hc,he₂⟩
    all_goals exact ⟨zero_lt_one,mul_one _⟩

private theorem large (x : Vec) (hx : ∀ i, 0 < x i) (ha : 1 < x 0)
    (hab : x 0*x 1 < 1) (hac : x 0*x 2 < 1) :
    ∃ z, (∀ i, 0 ≤ z i) ∧ Represents (chart 1) x z := by
  let a := x 0
  let b := x 1
  let c := x 2
  let B := a*b/(1-a*b)
  let C := a*c/(1-a*c)
  let z : Vec := ![a-1,B,C,x 3,x 4,x 5]
  have ha₀ : 0 < a := hx 0
  have hA : 0 < a-1 := sub_pos.mpr ha
  obtain ⟨hB,hbe⟩ := logistic (mul_pos (hx 0) (hx 1)) hab
  obtain ⟨hC,hce⟩ := logistic (mul_pos (hx 0) (hx 2)) hac
  have ha' : 1+(a-1) = a := by ring
  refine ⟨z,?_,replay 1 x z ?_⟩
  · intro i
    fin_cases i <;> first | exact hA.le | exact hB.le | exact hC.le | exact (hx _).le
  · intro i
    fin_cases i
    · exact ⟨zero_lt_one,(mul_one _).trans ha'.symm⟩
    · change 0 < (1+(a-1))*(1+B) ∧ b*((1+(a-1))*(1+B)) = B
      rw [ha']
      exact ⟨by positivity, (show b*(a*(1+B))=(a*b)*(1+B) by ring).trans hbe⟩
    · change 0 < (1+(a-1))*(1+C) ∧ c*((1+(a-1))*(1+C)) = C
      rw [ha']
      exact ⟨by positivity, (show c*(a*(1+C))=(a*c)*(1+C) by ring).trans hce⟩
    all_goals exact ⟨zero_lt_one,mul_one _⟩

private theorem one_cap (x : Vec) (hx : ∀ i, 0 < x i) (ha : 1 < x 0) (hb : x 1 < x 0)
    (hab : 1 < x 0*x 1) (hac : x 0*x 2 < 1) (heCap : 0 < cap (x 0) (x 1) (x 4)) :
    ∃ z, (∀ i, 0 ≤ z i) ∧ Represents (chart 2) x z := by
  let a := x 0
  let b := x 1
  let c := x 2
  let e := x 4
  let B := (a*b-1)/(a*(a-b))
  let C := a*c/(1-a*c)
  let E := e*(a*b-1)/cap a b e
  let z : Vec := ![a-1,B,C,x 3,E,x 5]
  have ha₀ : 0 < a := hx 0
  have hA : 0 < a-1 := sub_pos.mpr ha
  obtain ⟨hB,hbe⟩ := above ha₀ hb hab
  have hB' : 0 < B := hB
  obtain ⟨hC,hce⟩ := logistic (mul_pos (hx 0) (hx 2)) hac
  have hC' : 0 < C := hC
  obtain ⟨hE,hee⟩ := cap_lift (hx 4) hab heCap
  have hE' : 0 < E := hE
  have ha' : 1+(a-1) = a := by ring
  refine ⟨z,?_,replay 2 x z ?_⟩
  · intro i
    fin_cases i <;> first | exact hA.le | exact hB.le | exact hC.le | exact hE.le | exact (hx _).le
  · intro i
    fin_cases i
    · exact ⟨zero_lt_one,(mul_one _).trans ha'.symm⟩
    · change 0 < (1+(a-1))*(1+B) ∧ b*((1+(a-1))*(1+B)) = 1+(1+(a-1))^2*B
      rw [ha']
      exact ⟨by positivity,hbe⟩
    · change 0 < (1+(a-1))*(1+C) ∧ c*((1+(a-1))*(1+C)) = C
      rw [ha']
      exact ⟨by positivity, (show c*(a*(1+C))=(a*c)*(1+C) by ring).trans hce⟩
    · exact ⟨zero_lt_one,mul_one _⟩
    · change 0 < (1+(a-1))*(a-1)*B*(1+E) ∧
        e*((1+(a-1))*(a-1)*B*(1+E)) = (1+(1+(a-1)))*(1+(1+(a-1))*B)*E
      rw [ha']
      exact ⟨by positivity,transport (sub_pos.mpr hab).ne' hee (cap_e_ratio a b B ha₀ hB' hbe)⟩
    · exact ⟨zero_lt_one,mul_one _⟩

set_option maxHeartbeats 1700000 in
private theorem two_caps (x : Vec) (hx : ∀ i, 0 < x i) (ha : 1 < x 0) (hb : x 1 < x 0)
    (hab : 1 < x 0*x 1) (hac : 1 < x 0*x 2) (hbc : x 1*x 2 < 1)
    (heCap : 0 < cap (x 0) (x 1) (x 4)) (hfCap : 0 < cap (x 0) (x 2) (x 5)) :
    ∃ z, (∀ i, 0 ≤ z i) ∧ Represents (chart 3) x z := by
  let a := x 0
  let b := x 1
  let c := x 2
  let e := x 4
  let f := x 5
  let B := (a*b-1)/(a*(a-b))
  let C := b*(a*c-1)/(a*(1-b*c))
  let E := e*(a*b-1)/cap a b e
  let F := f*(a*c-1)/cap a c f
  let z : Vec := ![a-1,B,C,x 3,E,F]
  have ha₀ : 0 < a := hx 0
  have hb₀ : 0 < b := hx 1
  have hA : 0 < a-1 := sub_pos.mpr ha
  obtain ⟨hB,hbe⟩ := above ha₀ hb hab
  have hB' : 0 < B := hB
  have hC : 0 < C := div_pos (mul_pos hb₀ (sub_pos.mpr hac)) (mul_pos ha₀ (sub_pos.mpr hbc))
  have hce : c*(a*b*(1+C)) = b+a*C := by
    have h : C*(a*(1-b*c)) = b*(a*c-1) := div_mul_cancel₀ _ (mul_pos ha₀ (sub_pos.mpr hbc)).ne'
    linear_combination -h
  obtain ⟨hE,hee⟩ := cap_lift (hx 4) hab heCap
  obtain ⟨hF,hfe⟩ := cap_lift (hx 5) hac hfCap
  have hE' : 0 < E := hE
  have hF' : 0 < F := hF
  have ha' : 1+(a-1) = a := by ring
  refine ⟨z,?_,replay 3 x z ?_⟩
  · intro i
    fin_cases i <;> first | exact hA.le | exact hB.le | exact hC.le | exact hE.le | exact hF.le | exact (hx _).le
  · intro i
    fin_cases i
    · exact ⟨zero_lt_one,(mul_one _).trans ha'.symm⟩
    · change 0 < (1+(a-1))*(1+B) ∧ b*((1+(a-1))*(1+B)) = 1+(1+(a-1))^2*B
      rw [ha']
      exact ⟨by positivity,hbe⟩
    · change 0 < (1+(a-1))*(1+(1+(a-1))^2*B)*(1+C) ∧
        c*((1+(a-1))*(1+(1+(a-1))^2*B)*(1+C)) =
          1+(1+(a-1))^2*B+(1+(a-1))*C*((1+(a-1))*(1+B))
      rw [ha',← hbe]
      refine ⟨by positivity,?_⟩
      calc
        _ = (a*(1+B))*(c*(a*b*(1+C))) := by ring
        _ = _ := by rw [hce]; ring
    · exact ⟨zero_lt_one,mul_one _⟩
    · change 0 < (1+(a-1))*(a-1)*B*(1+E) ∧
        e*((1+(a-1))*(a-1)*B*(1+E)) = (1+(1+(a-1)))*(1+(1+(a-1))*B)*E
      rw [ha']
      exact ⟨by positivity,transport (sub_pos.mpr hab).ne' hee (cap_e_ratio a b B ha₀ hB' hbe)⟩
    · change 0 < (1+(a-1))*(a-1)*C*(1+F) ∧
        f*((1+(a-1))*(a-1)*C*(1+F)) = (1+(1+(a-1)))*(1+(1+(a-1))^2*B+
          (1+(a-1))*C*(1+(1+(a-1))*B))*F
      rw [ha']
      exact ⟨by positivity,transport (sub_pos.mpr hac).ne' hfe (cap_f_ratio a b c B C ha₀ hB' hC hbe hce)⟩

set_option maxHeartbeats 1700000 in
private theorem three_caps (x : Vec) (hx : ∀ i, 0 < x i) (hOrder : x 2 < x 1 ∧ x 1 < x 0)
    (hb : 1 < x 1) (hab : 1 < x 0*x 1) (hac : 1 < x 0*x 2)
    (hbc : 1 < x 1*x 2) (hCap : Capped x) :
    ∃ z, (∀ i, 0 ≤ z i) ∧ Represents (chart 4) x z := by
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let e := x 4
  let f := x 5
  let C := (b*c-1)/(b*(b-c))
  let D := d*(b*c-1)/cap b c d
  let E := e*(a*b-1)/cap a b e
  let F := f*(a*c-1)/cap a c f
  let z : Vec := ![a-b,b-1,C,D,E,F]
  let p := 1+b^2*C
  let q := b*(1+C)
  have hb₀ : 0 < b := hx 1
  have hA : 0 ≤ a-b := sub_nonneg.mpr hOrder.2.le
  have hB : 0 ≤ b-1 := sub_nonneg.mpr hb.le
  obtain ⟨hC,hce⟩ := above hb₀ hOrder.1 hbc
  have hC' : 0 < C := hC
  have hce' : c*q = p := hce
  have hq : 0 < q := by dsimp only [q]; positivity
  obtain ⟨hD,hde⟩ := cap_lift (hx 3) hbc hCap.1
  obtain ⟨hE,hee⟩ := cap_lift (hx 4) hab hCap.2.1
  obtain ⟨hF,hfe⟩ := cap_lift (hx 5) hac hCap.2.2
  have hD' : 0 < D := hD
  have hE' : 0 < E := hE
  have hF' : 0 < F := hF
  have hb' : 1+(b-1) = b := by ring
  have ha' : b+(a-b) = a := by ring
  let v := 1+(b-1)
  let u := v+(a-b)
  refine ⟨z,?_,replay 4 x z ?_⟩
  · intro i
    fin_cases i <;> first | exact hA | exact hB | exact hC.le | exact hD.le | exact hE.le | exact hF.le
  · intro i
    fin_cases i
    · exact ⟨zero_lt_one,by change a*1 = 1+(b-1)+(a-b); rw [hb',ha',mul_one]⟩
    · exact ⟨zero_lt_one,(mul_one _).trans hb'.symm⟩
    · change 0 < (1+(b-1))*(1+C) ∧ c*((1+(b-1))*(1+C)) = 1+(1+(b-1))^2*C
      rw [hb']
      exact ⟨hq,hce'⟩
    · change 0 < (v*(1+v^2*C)-v*(1+C))*(1+D) ∧
        d*((v*(1+v^2*C)-v*(1+C))*(1+D)) = (1+v)*((1+v^2*C)+v*(1+C))*D
      have hPos : 0 < b*p-q := by rw [← hce']; nlinarith only [mul_pos hq (sub_pos.mpr hbc)]
      simp only [v,hb']
      change 0 < (b*p-q)*(1+D) ∧ d*((b*p-q)*(1+D)) = (1+b)*(p+q)*D
      refine ⟨by positivity,?_⟩
      rw [← hce']
      linear_combination q*hde
    · change 0 < (u*v-1)*(1+E) ∧ e*((u*v-1)*(1+E)) = (1+u)*(1+v)*E
      simp only [u,v,hb',ha']
      exact ⟨mul_pos (sub_pos.mpr hab) (by positivity),hee⟩
    · change 0 < (u*(1+v^2*C)-v*(1+C))*(1+F) ∧
        f*((u*(1+v^2*C)-v*(1+C))*(1+F)) = (1+u)*((1+v^2*C)+v*(1+C))*F
      have hPos : 0 < a*p-q := by rw [← hce']; nlinarith only [mul_pos hq (sub_pos.mpr hac)]
      simp only [u,v,hb',ha']
      change 0 < (a*p-q)*(1+F) ∧ f*((a*p-q)*(1+F)) = (1+a)*(p+q)*F
      refine ⟨by positivity,?_⟩
      rw [← hce']
      linear_combination q*hfe

/-- After ordering a generic singleton triple, the active caps determine its chart. -/
theorem cover (x : Vec) (hx : ∀ i, 0 < x i) (hs : x 2 < x 1 ∧ x 1 < x 0)
    (hg : Generic x) (hc : Capped x) : ∃ i z, (∀ j, 0 ≤ z j) ∧ Represents (chart i) x z := by
  have ha : x 0 ≠ 1 := (hg 0 1 (by decide)).1
  have hab : x 0*x 1 ≠ 1 := (hg 0 1 (by decide)).2.2
  have hac : x 0*x 2 ≠ 1 := (hg 0 2 (by decide)).2.2
  have hbc : x 1*x 2 ≠ 1 := (hg 1 2 (by decide)).2.2
  rcases lt_or_gt_of_ne ha with hsa | hla
  · obtain ⟨z,hz,hr⟩ := small x hx (fun j => by fin_cases j <;> first | exact hsa | exact hs.2.trans hsa |
      exact hs.1.trans (hs.2.trans hsa))
    exact ⟨0,z,hz,hr⟩
  rcases lt_or_gt_of_ne hab with hsab | hlab
  · have hsac := (mul_lt_mul_of_pos_left hs.1 (hx 0)).trans hsab
    obtain ⟨z,hz,hr⟩ := large x hx hla hsab hsac
    exact ⟨1,z,hz,hr⟩
  rcases lt_or_gt_of_ne hac with hsac | hlac
  · obtain ⟨z,hz,hr⟩ := one_cap x hx hla hs.2 hlab hsac hc.2.1
    exact ⟨2,z,hz,hr⟩
  rcases lt_or_gt_of_ne hbc with hsbc | hlbc
  · obtain ⟨z,hz,hr⟩ := two_caps x hx hla hs.2 hlab hlac hsbc hc.2.1 hc.2.2
    exact ⟨3,z,hz,hr⟩
  have hb : 1 < x 1 := by
    by_contra! hn
    have hl : x 1*x 2 ≤ 1 := by
      simpa using mul_le_mul hn (hs.1.le.trans hn) (hx 2).le (zero_le_one : (0:ℝ)≤1)
    exact hlbc.not_ge hl
  obtain ⟨z,hz,hr⟩ := three_caps x hx hs hb hlab hlac hlbc hc
  exact ⟨4,z,hz,hr⟩

end OMA.MDO4.SixRow96ChartGeometry
