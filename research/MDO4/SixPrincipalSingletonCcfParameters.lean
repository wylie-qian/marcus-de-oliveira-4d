import MDO4.SixPrincipalSingletonCcfValues
import MDO4.SixPrincipalSingletonCosts

/-! The principal and shifted-CCF coordinate choices for section 2. -/

namespace OMA.MDO4.SixPrincipalSingletonCcfParameters

open scoped BigOperators
open SpectralOrbit (Unitary4)
open SectionExpression (Expr)
open SixPrincipalSingletonCosts (axes Within)
open SixPrincipalSingletonCcfData (principal)
open FiveChamberCertificate (coordinate constant)

def firstThree : Fin 3 ↪ Fin 6 := ⟨![0,1,2],by decide +kernel⟩

/-- Join the three principal parameters and the three CCF parameters. -/
def combine {R : Type*} (w z : Fin 3 → R) : Fin 6 → R := ![w 0,w 1,w 2,z 0,z 1,z 2]

theorem combine_nonneg (w z : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i) (i : Fin 6) :
    0 ≤ combine w z i := by
  fin_cases i
  · exact hw 0
  · exact hw 1
  · exact hw 2
  · exact hz 0
  · exact hz 1
  · exact hz 2

private theorem combine_firstThree {R : Type*} (w z : Fin 3 → R) : combine w z ∘ firstThree = w := by
  funext i
  fin_cases i <;> rfl

private def lifted : Expr 3 → Expr 6
  | .table l => .table (SectionEmbedding.liftTable firstThree l)
  | .add a b => .add (lifted a) (lifted b)
  | .mul a b => .mul (lifted a) (lifted b)
  | .neg a => .neg (lifted a)

private theorem lifted_value (e : Expr 3) (z : Fin 6 → ℝ) : (lifted e).value z = e.value (z ∘ firstThree) := by
  induction e with
  | table l => exact SectionEmbedding.value_lift firstThree firstThree.injective l z
  | add a b ha hb => simp only [lifted,Expr.value,ha,hb]
  | mul a b ha hb => simp only [lifted,Expr.value,ha,hb]
  | neg a ha => simp only [lifted,Expr.value,ha]

private def oldIndex : Fin 4 → Fin 7 := ![0,1,3,5]

private def entries (p : Fin 4) : Fin 3 → Expr 6 :=
  ![(principal p).first,(principal p).second,(principal p).third]

private theorem principal_numerator (p : Fin 4) (i : Fin 3) (w z : Fin 3 → ℝ) :
    (entries p i).value (combine w z) = ((PrincipalCharts.three (oldIndex p)).numerator i).value w := by
  have hc : ∀ p : Fin 4, ∀ i : Fin 3, SectionExpression.check 2 (entries p i)
      (lifted ((PrincipalCharts.three (oldIndex p)).numerator i)) = true := by decide +kernel
  have h := SectionExpression.value_eq_of_check 2 _ _ (hc p i) (combine w z)
  rwa [lifted_value,combine_firstThree] at h

private theorem principal_denominator (p : Fin 4) (w z : Fin 3 → ℝ) :
    (principal p).denominator.value (combine w z) = (PrincipalCharts.three (oldIndex p)).denominator.value w := by
  have hc : ∀ p : Fin 4, SectionExpression.check 2 (principal p).denominator
      (lifted ((PrincipalCharts.three (oldIndex p)).denominator)) = true := by decide +kernel
  have h := SectionExpression.value_eq_of_check 2 _ _ (hc p) (combine w z)
  rwa [lifted_value,combine_firstThree] at h

structure PrincipalRep (p : Fin 4) (x z : Fin 6 → ℝ) : Prop where
  positive : 0 < (principal p).denominator.value z
  first : x 0*(principal p).denominator.value z = (principal p).first.value z
  second : x 1*(principal p).denominator.value z = (principal p).second.value z
  third : x 2*(principal p).denominator.value z = (principal p).third.value z

theorem PrincipalRep.slack {p : Fin 4} {x z : Fin 6 → ℝ} (h : PrincipalRep p x z) :
    (principal p).slack.value z = (1-x 0*(x 1+x 2))*((principal p).denominator.value z)^2 := by
  rw [SixPrincipalSingletonCcfData.slack_value, ← h.first, ← h.second, ← h.third]
  ring

/-- The physical three-principal projection uses four charts after ordering the last two coefficients. -/
theorem principal_parameters (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) (hc : Within U x)
    (ha : x 0 < 1) (hcb : x 2 ≤ x 1) : ∃ (p : Fin 4) (w : Fin 3 → ℝ),
      (∀ i, 0 ≤ w i) ∧ ∀ z, PrincipalRep p x (combine w z) := by
  have hrestrict := SectionEmbedding.restrict_budget U 0 PrincipalCharts.firstThree axes firstThree
    (by decide +kernel) x (fun i => (hx i).le) hc
  obtain ⟨j,w,hw,hrep⟩ := PrincipalCharts.unitary_three (BudgetSymmetry.stabilizerUnitary 0 U)
    (x ∘ firstThree) (fun i => (hx (firstThree i)).le) hrestrict
  have hchoose (p : Fin 4) (hj : j = oldIndex p) : ∃ (i : Fin 4) (w : Fin 3 → ℝ),
      (∀ i, 0 ≤ w i) ∧ ∀ z, PrincipalRep i x (combine w z) := by
    rw [hj] at hrep
    refine ⟨p,w,hw,fun z => ⟨?_,?_,?_,?_⟩⟩
    · simpa only [principal_denominator] using hrep.1
    · have h := principal_numerator p 0 w z
      change (principal p).first.value (combine w z) = _ at h
      rw [principal_denominator,h,hrep.2 0]
      change x 0*_ = _*x 0
      exact mul_comm _ _
    · have h := principal_numerator p 1 w z
      change (principal p).second.value (combine w z) = _ at h
      rw [principal_denominator,h,hrep.2 1]
      change x 1*_ = _*x 1
      exact mul_comm _ _
    · have h := principal_numerator p 2 w z
      change (principal p).third.value (combine w z) = _ at h
      rw [principal_denominator,h,hrep.2 2]
      change x 2*_ = _*x 2
      exact mul_comm _ _
  fin_cases j
  · exact hchoose 0 rfl
  · exact hchoose 1 rfl
  · let p := PrincipalCharts.three 2
    have he : (p.numerator 2).value w = (p.numerator 0).value w+(p.numerator 1).value w+w 0 := by
      simpa [Expr.value] using SectionExpression.value_eq_of_check 1 (p.numerator 2)
        (.add (.add (p.numerator 0) (p.numerator 1)) (coordinate 0)) (by decide +kernel) w
    have ha' : (p.numerator 0).value w = p.denominator.value w*x 0 := hrep.2 0
    have hb' : (p.numerator 1).value w = p.denominator.value w*x 1 := hrep.2 1
    have hc' : (p.numerator 2).value w = p.denominator.value w*x 2 := hrep.2 2
    have hv : 0 < p.denominator.value w := hrep.1
    exfalso
    nlinarith only [he,ha',hb',hc',hw 0,mul_le_mul_of_nonneg_left hcb hv.le,mul_pos hv (hx 0)]
  · exact hchoose 2 rfl
  · let p := PrincipalCharts.three 4
    have he : (p.numerator 0).value w = (1+w 0)*p.denominator.value w := by
      simpa [Expr.value] using SectionExpression.value_eq_of_check 2 (p.numerator 0)
        (.mul (.add (constant 1) (coordinate 0)) p.denominator) (by decide +kernel) w
    have ha' : (p.numerator 0).value w = p.denominator.value w*x 0 := hrep.2 0
    have hv : 0 < p.denominator.value w := hrep.1
    exfalso
    nlinarith only [he,ha',mul_nonneg hv.le (hw 0),mul_lt_mul_of_pos_left ha hv]
  · exact hchoose 3 rfl
  · let p := PrincipalCharts.three 6
    have hc' : (p.numerator 2).value w = (1+w 2)*p.denominator.value w := by
      simpa [Expr.value] using SectionExpression.value_eq_of_check 2 (p.numerator 2)
        (.mul (.add (constant 1) (coordinate 2)) p.denominator) (by decide +kernel) w
    have hb' : (p.numerator 1).value w = w 1 := by
      simpa using SectionExpression.value_eq_of_check 2 (p.numerator 1) (coordinate 1) (by decide +kernel) w
    have hv' : p.denominator.value w = (1+w 2)*(1+w 0+w 1) := by
      simpa [Expr.value,add_assoc] using SectionExpression.value_eq_of_check 2 p.denominator
        (.mul (.add (constant 1) (coordinate 2)) (.add (.add (constant 1) (coordinate 0)) (coordinate 1)))
        (by decide +kernel) w
    have hb'' : (p.numerator 1).value w = p.denominator.value w*x 1 := hrep.2 1
    have hc'' : (p.numerator 2).value w = p.denominator.value w*x 2 := hrep.2 2
    have hv : 0 < p.denominator.value w := hrep.1
    exfalso
    nlinarith only [hb',hc',hv',hb'',hc'',mul_nonneg (hw 2) hv.le,
      mul_le_mul_of_nonneg_left hcb hv.le,hw 0,mul_nonneg (hw 2) (add_nonneg (add_nonneg zero_le_one (hw 0)) (hw 1))]

/-- The three normalized CCF coordinate equations, with the denominator signs needed in the high charts. -/
def Normalized (q : Fin 3) (a D E F : ℝ) (z : Fin 3 → ℝ) : Prop :=
  match q.val with
  | 0 => E*(1+z 1) = z 1 ∧ D*(E+a)*(1+z 0) = 1 ∧ F = z 2
  | 1 => E*(1+z 1) = z 1 ∧ D*(E+a) = 1+z 0 ∧ 0 < z 0 ∧
      F*z 0*(1+z 2) = (1+D)*(1+E+a)*z 2
  | _ => E = 1+z 1 ∧ D = 1+z 1+z 0 ∧ 0 < D*(E+a)-1 ∧
      F*(D*(E+a)-1)*(1+z 2) = (1+D)*(1+E+a)*z 2

theorem normalized_face {q : Fin 3} {a D E F : ℝ} {z : Fin 3 → ℝ} (h : Normalized q a D E F z) :
    Normalized q a D E 0 (Function.update z 2 0) := by
  fin_cases q <;> simp [Normalized] at h ⊢
  · exact ⟨h.1,h.2.1⟩
  · exact ⟨h.1,h.2.1,h.2.2.1⟩
  · exact ⟨h.1,h.2.1,h.2.2.1⟩

/-- The low chart includes equality of the normalized product with one. -/
theorem ccf_parameters {a D E F : ℝ} (ha : 0 < a) (hD : 0 < D) (hE : 0 < E) (hF : 0 < F)
    (hED : E ≤ D) (h : 0 < (1+D)*(1+E+a)+F*(1-D*(E+a))) :
    ∃ (q : Fin 3) (z : Fin 3 → ℝ), (∀ i, 0 ≤ z i) ∧ Normalized q a D E F z := by
  let P := D*(E+a)
  let M := (1+D)*(1+E+a)
  have hp : 0 < P := mul_pos hD (add_pos hE ha)
  have hEeq {y : ℝ} (hy : y = E/(1-E)) (hE₁ : E < 1) : E*(1+y) = y := by
    rw [hy]
    field_simp [(sub_pos.mpr hE₁).ne']; ring
  by_cases hP : P ≤ 1
  · have hE₁ : E < 1 := by
      by_contra! h₁
      have h₂ : 1 ≤ D := h₁.trans hED
      dsimp only [P] at hP
      nlinarith only [hP,h₁,mul_le_mul_of_nonneg_right h₂ (add_nonneg hE.le ha.le),ha]
    let x := 1/P-1
    let y := E/(1-E)
    have hx : 0 ≤ x := sub_nonneg.mpr ((le_div_iff₀ hp).2 (by simpa using hP))
    have hy : 0 ≤ y := div_nonneg hE.le (sub_nonneg.mpr hE₁.le)
    refine ⟨0,![x,y,F],?_,?_⟩
    · intro i; fin_cases i
      · exact hx
      · exact hy
      · exact hF.le
    change E*(1+y) = y ∧ P*(1+x) = 1 ∧ F = F
    refine ⟨hEeq rfl hE₁,?_,rfl⟩
    dsimp only [x]
    field_simp [hp.ne']; ring
  · have hW : 0 < P-1 := sub_pos.mpr (lt_of_not_ge hP)
    let W := P-1
    let z := F*W/(M-F*W)
    have hgap : 0 < M-F*W := by
      dsimp only [M,W,P]
      nlinarith only [h]
    have hz : 0 ≤ z := div_nonneg (mul_nonneg hF.le hW.le) hgap.le
    have hzeq : F*W*(1+z) = M*z := by
      dsimp only [z]
      field_simp [hgap.ne']; ring
    by_cases hE₁ : E < 1
    · let y := E/(1-E)
      refine ⟨1,![W,y,z],?_,?_⟩
      · intro i; fin_cases i
        · exact hW.le
        · exact div_nonneg hE.le (sub_nonneg.mpr hE₁.le)
        · exact hz
      change E*(1+y) = y ∧ P = 1+W ∧ 0 < W ∧ F*W*(1+z) = M*z
      exact ⟨hEeq rfl hE₁,by dsimp only [W]; ring,hW,hzeq⟩
    · let x := D-E
      let y := E-1
      refine ⟨2,![x,y,z],?_,?_⟩
      · intro i; fin_cases i
        · exact sub_nonneg.mpr hED
        · exact sub_nonneg.mpr (le_of_not_gt hE₁)
        · exact hz
      change E = 1+y ∧ D = 1+y+x ∧ 0 < W ∧ F*W*(1+z) = M*z
      exact ⟨by dsimp only [y]; ring,by dsimp only [x,y]; ring,hW,hzeq⟩

end OMA.MDO4.SixPrincipalSingletonCcfParameters
