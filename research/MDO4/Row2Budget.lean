import MDO4.Row2Quadratic
import MDO4.Row2Parts
import MDO4.Row2Endpoint
import MDO4.Row2Vertex
import MDO4.Row5Positivity
import MDO4.SixPrincipalSingletonHarmonic

/-! The original section 2 budget using the uncompressed quadratic endpoint. -/
namespace OMA.MDO4.Row2Budget

open SpectralOrbit (Unitary4)
open BudgetSymmetry (stabilizerUnitary)
open SixPrincipalSingletonCosts (axes Within)
open Row2Parts (q)
open Row2EndpointData (principal)
open SectionPolynomial (value)
open SectionExpression (Expr)
open FiveChamberCertificate (coordinate constant)
open scoped BigOperators

private def firstThree : Fin 3 ↪ Fin 6 := ⟨![0,1,2],by decide⟩

private theorem principal_cover (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) (hc : Within U x)
    (ha : x 0 < 1) (hcb : x 2 ≤ x 1) : ∃ (p : Fin 4) (w : Fin 3 → ℝ),
      (∀ i, 0 ≤ w i) ∧ ProjectiveSection.Represents (principal p) ![x 0,x 1,x 2] w := by
  have hrestrict := SectionEmbedding.restrict_budget U 0 PrincipalCharts.firstThree axes firstThree
    (by decide +kernel) x (fun i => (hx i).le) hc
  obtain ⟨j,w,hw,hrep⟩ := PrincipalCharts.unitary_three (stabilizerUnitary 0 U)
    (x ∘ firstThree) (fun i => (hx (firstThree i)).le) hrestrict
  have heq : x ∘ firstThree = (![x 0,x 1,x 2] : Fin 3 → ℝ) := by funext i; fin_cases i <;> rfl
  rw [heq] at hrep
  fin_cases j
  · exact ⟨0,w,hw,hrep⟩
  · exact ⟨1,w,hw,hrep⟩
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
  · exact ⟨2,w,hw,hrep⟩
  · let p := PrincipalCharts.three 4
    have he : (p.numerator 0).value w = (1+w 0)*p.denominator.value w := by
      simpa [Expr.value] using SectionExpression.value_eq_of_check 2 (p.numerator 0)
        (.mul (.add (constant 1) (coordinate 0)) p.denominator) (by decide +kernel) w
    have ha' : (p.numerator 0).value w = p.denominator.value w*x 0 := hrep.2 0
    have hv : 0 < p.denominator.value w := hrep.1
    exfalso
    nlinarith only [he,ha',mul_nonneg hv.le (hw 0),mul_lt_mul_of_pos_left ha hv]
  · exact ⟨3,w,hw,hrep⟩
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

private theorem principal_bounds (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) (hc : Within U x) :
    Row5Positivity.PrincipalBounds (x 0) (x 1) (x 2) := by
  have hn (i : Fin 6) := (hx i).le
  have hA := PrincipalSectionPositivity.unitary_slack_pos U axes 0 {1,2}
    (by decide +kernel) (by decide +kernel) (by decide) x hn hc
  have hB := PrincipalSectionPositivity.unitary_slack_pos U axes 1 {0,2}
    (by decide +kernel) (by decide +kernel) (by decide) x hn hc
  have hC := PrincipalSectionPositivity.unitary_slack_pos U axes 2 {0,1}
    (by decide +kernel) (by decide +kernel) (by decide) x hn hc
  refine ⟨hx 0,hx 1,hx 2,?_,?_,?_⟩
  · simpa only [Finset.sum_insert (by decide : (1 : Fin 6) ∉ ({2} : Finset (Fin 6))),
      Finset.sum_singleton] using sub_pos.mp hA
  · simpa only [Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({2} : Finset (Fin 6))),
      Finset.sum_singleton] using sub_pos.mp hB
  · simpa only [Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({1} : Finset (Fin 6))),
      Finset.sum_singleton] using sub_pos.mp hC

private theorem principal_const {a b c : ℝ} (h : Row5Positivity.PrincipalBounds a b c) :
    0 < Row5Polynomial.principal a b c := by
  have pos := Row5Positivity.positive (d := 0) (e := 0) (f := 0) h le_rfl le_rfl le_rfl
    (by simp [Row5Polynomial.cost]) (by simp [Row5Polynomial.cost])
  have factor : 0 < (1+b)*((1+a)*(1+c)) := by
    have h₀ := h.a_pos.le
    have h₁ := h.b_pos.le
    have h₂ := h.c_pos.le
    positivity
  apply (mul_pos_iff_of_pos_left factor).mp
  simpa [Row5Polynomial.value,Row5Polynomial.q0,Row5Polynomial.rest0,mul_assoc] using pos

private theorem leading_bound {a b c d e r : ℝ} (pr : Row5Positivity.PrincipalBounds a b c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hr : 1 ≤ r) (h : 0 ≤ q 2 a b c (r*d) (r*e)) : 0 ≤ q 2 a b c d e := by
  let p := b*c
  let s := b+c
  let t := d+e
  let v := d*e
  let L := 1+s+p
  let V₀ := L*(Row5Polynomial.principal a b c+a*(a+1)*(1-p))
  let V₁ := (a^2+1)*L*t
  let V₂ := (2*a^2*p+a^2*s-2*a*p+2*a+2*p+s)*v-a*t^2
  let V₃ := (a^2+1)*t*v
  let V₄ := (a^2-a+1)*v^2
  have eqn (z : ℝ) : q 2 a b c (z*d) (z*e) = V₀+z*V₁+z^2*V₂-z^3*V₃-z^4*V₄ := by
    rw [Row2Parts.leading]
    dsimp only [Row2Parts.radial,V₀,V₁,V₂,V₃,V₄,Row5Polynomial.principal,Row5Polynomial.pairSum,L,t,v,s,p]
    ring
  have ha := pr.a_pos.le
  have hb := pr.b_pos.le
  have hc := pr.c_pos.le
  have hp : p ≤ 1 := by dsimp only [p]; nlinarith only [pr.middle,mul_nonneg ha hb]
  have hconst := (principal_const pr).le
  have hp' := sub_nonneg.mpr hp
  have h₀ : 0 ≤ V₀ := by dsimp only [V₀,L,s]; positivity
  have h₁ : 0 ≤ V₁ := by dsimp only [V₁,L,s,p,t]; positivity
  have h₃ : 0 ≤ V₃ := by dsimp only [V₃,t,v]; positivity
  have hC : 0 ≤ a^2-a+1 := by nlinarith only [sq_nonneg (a-1/2)]
  have h₄ : 0 ≤ V₄ := by dsimp only [V₄]; positivity
  have hr' := Row2Quadratic.nonneg_of_radial_boundary hr h₀ h₁ h₃ h₄ (eqn r ▸ h)
  have hone := eqn 1
  simp only [one_mul,one_pow] at hone
  exact hone.symm ▸ hr'

private theorem coefficient_continuous (k : ℕ) (a b c e : ℝ) : Continuous (fun d : ℝ => q k a b c d e) := by
  unfold q
  generalize Row2Parts.slice k = l
  induction l with
  | nil => simpa only [value] using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
  | cons t l ih =>
    have ht (i : Fin 5) : Continuous (fun d : ℝ => (![a,b,c,d,e] : Fin 5 → ℝ) i) := by
      fin_cases i <;> first | exact continuous_const | exact continuous_id
    have hp : Continuous (fun d : ℝ => ∏ i, (![a,b,c,d,e] : Fin 5 → ℝ) i ^ t.powers i) := by
      exact continuous_finsetProd _ (fun i _ => (ht i).pow _)
    exact (continuous_const.mul hp).add ih

private def productGap (a d e : ℝ) : ℝ := d*(e+a)-1
private def head (a d e : ℝ) : ℝ := (1+d)*(1+e+a)

private def endpoint (a b c d e : ℝ) : ℝ :=
  productGap a d e^2*q 0 a b c d e+productGap a d e*head a d e*q 1 a b c d e+
    head a d e^2*q 2 a b c d e

private theorem endpoint_nonneg (checks : ∀ (j : Fin 4) (high : Bool), Row2EndpointData.checked j high = true)
    (j : Fin 4) (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) {a b c d e : ℝ}
    (hp : ProjectiveSection.Represents (principal j) ![a,b,c] w) (ha : 0 < a) (he : 0 ≤ e)
    (hed : e ≤ d) (hH : 0 ≤ productGap a d e) : 0 ≤ endpoint a b c d e := by
  have interior (x : ℝ) (hx : e ≤ x) (hg : 0 < productGap a x e) : 0 ≤ endpoint a b c x e := by
    have h := Row2Endpoint.value_at_endpoint checks j w hw hp ha he hx hg rfl rfl
    rw [Row2Parts.value_eq] at h
    let H := productGap a x e
    let A := head a x e
    have hzero : H ≠ 0 := hg.ne'
    calc
      0 ≤ H^2*(q 0 a b c x e+(A/H)*q 1 a b c x e+(A/H)^2*q 2 a b c x e) := mul_nonneg (sq_nonneg _) h
      _ = endpoint a b c x e := by
        dsimp only [endpoint]
        change _ = H^2*_+H*A*_+A^2*_
        field_simp [hzero]
  by_cases hh : 0 < productGap a d e
  · exact interior d hed hh
  have h0 : productGap a d e = 0 := le_antisymm (le_of_not_gt hh) hH
  have hclosed : IsClosed {x : ℝ | 0 ≤ endpoint a b c x e} := by
    have hcont : Continuous (fun x : ℝ => endpoint a b c x e) := by
      have h₀ := coefficient_continuous 0 a b c e
      have h₁ := coefficient_continuous 1 a b c e
      have h₂ := coefficient_continuous 2 a b c e
      unfold endpoint head productGap
      fun_prop
    exact isClosed_Ici.preimage hcont
  have hsub : Set.Ioi d ⊆ {x : ℝ | 0 ≤ endpoint a b c x e} := by
    intro x hx
    have hx' : d < x := hx
    have hpos : 0 < productGap a x e := by
      unfold productGap at h0 ⊢
      nlinarith only [h0,mul_lt_mul_of_pos_right hx' (add_pos_of_nonneg_of_pos he ha)]
    exact interior x (hed.trans hx'.le) hpos
  exact hclosed.closure_subset (closure_mono hsub (by simp [closure_Ioi]))

private theorem scalar (endChecks : ∀ (j : Fin 4) (b : Bool), Row2EndpointData.checked j b = true)
    (vertexChecks : ∀ (j : Fin 4) (b : Bool), Row2Vertex.checked j b = true)
    (j : Fin 4) (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) {a b c d e f : ℝ}
    (hp : ProjectiveSection.Represents (principal j) ![a,b,c] w)
    (stars : Row5Positivity.PrincipalBounds a b c) (ha : a ≤ 1) (hd : 0 < d) (he : 0 ≤ e)
    (hed : e ≤ d) (hf : 0 ≤ f) (hccf : 0 < Row2Quadratic.shifted a d e f) :
    0 < value ![a,b,c,d,e,f] (SixSectionData.terms 2) := by
  obtain ⟨h₀,h₁⟩ := Row2Vertex.vertex_bound vertexChecks j w hw hp ha hd.le he
  have hccf' : 0 < head a d e-productGap a d e*f := by
    unfold head productGap Row2Quadratic.shifted at *
    nlinarith only [hccf]
  rw [Row2Parts.value_eq]
  refine Row2Quadratic.pos_of_endpoint h₀ hf hccf' h₁ ?_ (fun h => endpoint_nonneg endChecks j w hw hp stars.a_pos he hed h.le)
  intro hs
  obtain ⟨r,hr,hr'⟩ := Row2Quadratic.exists_radial_boundary stars.a_pos hd he (sub_nonpos.mp hs)
  have hrn := (zero_le_one : (0:ℝ) ≤ 1).trans hr
  have hh : productGap a (r*d) (r*e) = 0 := by simp [productGap,hr']
  have hN := endpoint_nonneg endChecks j w hw hp stars.a_pos (mul_nonneg hrn he)
    (mul_le_mul_of_nonneg_left hed hrn) hh.ge
  unfold endpoint at hN
  rw [hh] at hN
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,add_zero,zero_add] at hN
  have hA : 0 < head a (r*d) (r*e) := by
    have ha₀ := stars.a_pos.le
    unfold head
    positivity
  exact leading_bound stars hd.le he hr ((mul_nonneg_iff_of_pos_left (pow_pos hA 2)).mp hN)

private theorem ordered (endChecks : ∀ (j : Fin 4) (b : Bool), Row2EndpointData.checked j b = true)
    (vertexChecks : ∀ (j : Fin 4) (b : Bool), Row2Vertex.checked j b = true)
    (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) (hc : Within U x)
    (ha : x 0 < 1) (hpr : x 2 ≤ x 1) (hs : x 4 ≤ x 3) : 0 < value x (SixSectionData.terms 2) := by
  obtain ⟨j,w,hw,hp⟩ := principal_cover U x hx hc ha hpr
  let u := 1-x 0*(x 1+x 2)
  obtain ⟨hu, ht,_⟩ := SixPrincipalSingletonCosts.compressed_ccf U x (fun i => (hx i).le) hc
  have hu' : 0 < u := hu
  have hu₁ : u ≤ 1 := sub_le_self _ (mul_nonneg (hx 0).le (add_nonneg (hx 1).le (hx 2).le))
  have ht' : 0 < Row2Quadratic.shifted (x 0) (x 3/u) (x 4/u) (x 5/u) := ht
  have hcap := Row2Quadratic.shifted_of_scaled (hx 0).le (hx 3).le (hx 4).le (hx 5) hu' hu₁ ht'
  have proof := scalar endChecks vertexChecks j w hw hp (principal_bounds U x hx hc)
    ha.le (hx 3) (hx 4).le hs (hx 5).le hcap
  rwa [show (![x 0,x 1,x 2,x 3,x 4,x 5] : Fin 6 → ℝ) = x by funext i; fin_cases i <;> rfl] at proof

private def principalSwap : Fin 6 ≃ Fin 6 := Equiv.swap 1 2
private def singletonSwap : Fin 6 ≃ Fin 6 := Equiv.swap 3 4

private theorem permuted (r : Fin 24) (s : Fin 6 ≃ Fin 6) (U : Unitary4) (x : Fin 6 → ℝ)
    (hx : ∀ i, 0 < x i) (hc : Within U x)
    (hmap : ∀ i, ContactOrbitData.axis r (axes i) = axes (s i))
    (hsign : SectionExpression.check 3 (.table (SectionEmbedding.liftTable s (SixSectionData.terms 2)))
      (.table (SixSectionData.terms 2)) = true) :
    Within (stabilizerUnitary r U) (x ∘ s) ∧ value (x ∘ s) (SixSectionData.terms 2) =
      value x (SixSectionData.terms 2) := by
  refine ⟨SectionEmbedding.restrict_budget U r axes axes s.toEmbedding hmap x (fun i => (hx i).le) hc,?_⟩
  rw [← SectionEmbedding.value_lift s s.injective]
  exact SectionExpression.value_eq_of_check 3 _ _ hsign x

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem evaluate_pos_of_checks
    (endChecks : ∀ (j : Fin 4) (b : Bool), Row2EndpointData.checked j b = true)
    (vertexChecks : ∀ (j : Fin 4) (b : Bool), Row2Vertex.checked j b = true)
    (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) (hc : Within U x) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (SixSectionData.terms 2)) := by
  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial]
  by_cases ha : 1 ≤ x 0
  · exact SixPrincipalSingletonHarmonic.evaluate_pos U x hx hc ha
  have ha' := lt_of_not_ge ha
  have second (U₁ : Unitary4) (x₁ : Fin 6 → ℝ) (hn : ∀ i, 0 < x₁ i) (hcost : Within U₁ x₁)
      (ha₁ : x₁ 0 < 1) (hpr : x₁ 2 ≤ x₁ 1) : 0 < value x₁ (SixSectionData.terms 2) := by
    by_cases hs : x₁ 4 ≤ x₁ 3
    · exact ordered endChecks vertexChecks U₁ x₁ hn hcost ha₁ hpr hs
    · obtain ⟨hc',heq⟩ := permuted 7 singletonSwap U₁ x₁ hn hcost (by decide +kernel) (by decide +kernel)
      rw [← heq]
      exact ordered endChecks vertexChecks _ _ (fun i => hn (singletonSwap i)) hc' ha₁ hpr (le_of_lt (lt_of_not_ge hs))
  by_cases hpr : x 2 ≤ x 1
  · exact second U x hx hc ha' hpr
  · obtain ⟨hc',heq⟩ := permuted 1 principalSwap U x hx hc (by decide +kernel) (by decide +kernel)
    rw [← heq]
    exact second _ _ (fun i => hx (principalSwap i)) hc' ha' (le_of_lt (lt_of_not_ge hpr))

end OMA.MDO4.Row2Budget
