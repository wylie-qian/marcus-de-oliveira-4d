import MDO4.SixPrincipalSingletonCcfRepresentation
import MDO4.FiveCompleteSigns

/-! Apply checked CCF chart signs to the genuine six-axis budget. -/

namespace OMA.MDO4.SixPrincipalSingletonCcf

open scoped BigOperators
open SpectralOrbit (Unitary4)
open BudgetSymmetry (stabilizerUnitary)
open SixPrincipalSingletonCosts (axes Within compressed_ccf)
open SixPrincipalSingletonCcfData (chart clearing numerator term_bound)
open SixPrincipalSingletonCcfParameters (combine PrincipalRep Normalized)
open SectionPolynomial (value)
open SectionExpression (Expr)

private def faceMap : Fin 5 ↪ Fin 6 := ⟨![0,1,2,3,4],by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem face_pos (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (h : Within U x) :
    0 < value (Function.update x 5 0) (SixSectionData.terms 2) := by
  let face := Expr.table (SectionEmbedding.liftTable faceMap (FiveSectionData.terms 0))
  let cut := FiveChamberCoordinates.replace 5 (FiveChamberCertificate.constant 0)
    (.table (SixSectionData.terms 2))
  have heq : cut.value x = face.value x :=
    SectionExpression.value_eq_of_check 3 cut face (by decide +kernel) x
  have hp := FiveChamberGenerators.lift_pos U 0 (FiveSectionData.axes 0) axes faceMap
    faceMap.injective (by decide +kernel) _ (FiveCompleteSigns.evaluate_pos 0) x hx h
  change 0 < face.value x at hp
  rw [← heq] at hp
  simpa only [cut,FiveChamberCoordinates.replace_value,FiveChamberCertificate.constant_value,
    Int.cast_zero,Expr.value] using hp

private theorem tail_combine (w z : Fin 3 → ℝ) :
    (![combine w z 3,combine w z 4,combine w z 5] : Fin 3 → ℝ) = z := by
  funext i
  fin_cases i <;> rfl

/-- The cleared numerator on each chart is bounded below by its zero-crossed face. -/
def FaceBound : Prop := ∀ (p : Fin 4) (q : Fin 3) (z : Fin 6 → ℝ), (∀ i, 0 ≤ z i) →
  (numerator p q).value (Function.update z 5 0) ≤ (numerator p q).value z

private theorem ordered_pos (hcheck : FaceBound) (U : Unitary4) (x : Fin 6 → ℝ)
    (hx : ∀ i, 0 < x i) (hc : Within U x) (ha : x 0 < 1) (hpr : x 2 ≤ x 1) (hs : x 4 ≤ x 3) :
    0 < value x (SixSectionData.terms 2) := by
  let u := 1-x 0*(x 1+x 2)
  let D := x 3/u
  let E := x 4/u
  let F := x 5/u
  obtain ⟨hu,ht,_⟩ := compressed_ccf U x (fun i => (hx i).le) hc
  have hu' : 0 < u := hu
  have ht' : 0 < (1+D)*(1+E+x 0)+F*(1-D*(E+x 0)) := ht
  obtain ⟨p,w,hw,hprincipal⟩ := SixPrincipalSingletonCcfParameters.principal_parameters U x hx hc ha hpr
  obtain ⟨q,z,hz,hcoordinates⟩ := SixPrincipalSingletonCcfParameters.ccf_parameters (hx 0)
    (div_pos (hx 3) hu') (div_pos (hx 4) hu') (div_pos (hx 5) hu')
    (div_le_div_of_nonneg_right hs hu'.le) ht'
  let y := combine w z
  let z₀ := Function.update z 2 0
  let y₀ := combine w z₀
  let x₀ := Function.update x 5 0
  have hy : ∀ i, 0 ≤ y i := SixPrincipalSingletonCcfParameters.combine_nonneg w z hw hz
  have hz₀ (i : Fin 3) : 0 ≤ z₀ i := by
    by_cases hi : i = 2
    · subst i; simp [z₀]
    · simpa [z₀,hi] using hz i
  have hy₀ : ∀ i, 0 ≤ y₀ i := SixPrincipalSingletonCcfParameters.combine_nonneg w z₀ hw hz₀
  have hyface : y₀ = Function.update y 5 0 := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · change z₀ 0 = z 0; simp [z₀]
    · change z₀ 1 = z 1; simp [z₀]
    · change z₀ 2 = 0; simp [z₀]
  have hD : x 3 = u*D := by dsimp only [D]; field_simp [hu'.ne']
  have hE : x 4 = u*E := by dsimp only [E]; field_simp [hu'.ne']
  have hF : x 5 = u*F := by dsimp only [F]; field_simp [hu'.ne']
  have hnorm : Normalized q (x 0) D E F ![y 3,y 4,y 5] := by rwa [show _ = z from tail_combine w z]
  obtain ⟨hyrep,hclear⟩ := SixPrincipalSingletonCcfRepresentation.represents p q x y
    (hprincipal z) hy (hx 0) hnorm hD hE hF
  have hpr₀ : PrincipalRep p x₀ y₀ := by
    have hp := hprincipal z₀
    exact ⟨hp.positive,by simpa [x₀] using hp.first,by simpa [x₀] using hp.second,
      by simpa [x₀] using hp.third⟩
  have hnorm₀ : Normalized q (x₀ 0) D E 0 ![y₀ 3,y₀ 4,y₀ 5] := by
    rw [show _ = z₀ from tail_combine w z₀]
    simpa [x₀,z₀] using SixPrincipalSingletonCcfParameters.normalized_face hcoordinates
  obtain ⟨hyrep₀,hclear₀⟩ := SixPrincipalSingletonCcfRepresentation.represents p q x₀ y₀ hpr₀ hy₀
    (by simpa [x₀] using hx 0) hnorm₀ (by simpa [x₀,u] using hD)
    (by simpa [x₀,u] using hE) (by simp [x₀])
  have hanchor : 0 < (numerator p q).value y₀ := by
    rw [numerator,LaurentSection.cleared_value (chart p q) (clearing q) _ x₀ y₀ hyrep₀ (term_bound p q)]
    exact mul_pos hclear₀ (face_pos U x (fun i => (hx i).le) hc)
  have hmono := hcheck p q y hy
  rw [← hyface] at hmono
  have hpos := hanchor.trans_le hmono
  rw [numerator,LaurentSection.cleared_value (chart p q) (clearing q) _ x y hyrep (term_bound p q)] at hpos
  exact (mul_pos_iff_of_pos_left hclear).mp hpos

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

private theorem ordered_singletons (hcheck : FaceBound) (U : Unitary4) (x : Fin 6 → ℝ)
    (hx : ∀ i, 0 < x i) (hc : Within U x) (ha : x 0 < 1) (hpr : x 2 ≤ x 1) :
    0 < value x (SixSectionData.terms 2) := by
  by_cases hs : x 4 ≤ x 3
  · exact ordered_pos hcheck U x hx hc ha hpr hs
  · obtain ⟨hc',heq⟩ := permuted 7 singletonSwap U x hx hc (by decide +kernel) (by decide +kernel)
    rw [← heq]
    apply ordered_pos hcheck _ _ (fun i => hx (singletonSwap i)) hc'
    · exact ha
    · exact hpr
    · exact le_of_lt (lt_of_not_ge hs)

/-- A crossed-face bound on each CCF chart implies the remaining region of section 2. -/
theorem evaluate_pos (hcheck : FaceBound) (U : Unitary4) (x : Fin 6 → ℝ)
    (hx : ∀ i, 0 < x i) (hc : Within U x) (ha : x 0 < 1) : 0 < value x (SixSectionData.terms 2) := by
  by_cases hpr : x 2 ≤ x 1
  · exact ordered_singletons hcheck U x hx hc ha hpr
  · obtain ⟨hc',heq⟩ := permuted 1 principalSwap U x hx hc (by decide +kernel) (by decide +kernel)
    rw [← heq]
    exact ordered_singletons hcheck _ _ (fun i => hx (principalSwap i)) hc' ha (le_of_lt (lt_of_not_ge hpr))

end OMA.MDO4.SixPrincipalSingletonCcf
