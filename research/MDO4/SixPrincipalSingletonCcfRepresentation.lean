import MDO4.SixPrincipalSingletonCcfParameters

/-! The normalized budget charts represent the original polynomial and its zero-crossed face. -/

namespace OMA.MDO4.SixPrincipalSingletonCcfRepresentation

open SixPrincipalSingletonCcfData (principal chart clearing denominator_value numerator_value clearing_value)
open SixPrincipalSingletonCcfParameters (Normalized PrincipalRep)
open LaurentSection (Represents scalarProduct)

/-- The original coordinates and the strictly positive clearing product on each CCF chart. -/
theorem represents (p : Fin 4) (q : Fin 3) (x z : Fin 6 → ℝ) (h : PrincipalRep p x z)
    (hz : ∀ i, 0 ≤ z i) (ha : 0 < x 0) {D E F : ℝ}
    (hn : Normalized q (x 0) D E F ![z 3,z 4,z 5])
    (hd : x 3 = (1-x 0*(x 1+x 2))*D) (he : x 4 = (1-x 0*(x 1+x 2))*E)
    (hf : x 5 = (1-x 0*(x 1+x 2))*F) :
    Represents (chart p q) x z ∧ 0 < scalarProduct (chart p q) z (clearing q) := by
  let P := principal p
  let a := x 0
  let V := P.denominator.value z
  let U := 1-a*(x 1+x 2)
  let X := 1+z 3
  let Y := 1+z 4
  let Z := 1+z 5
  have hV : 0 < V := h.positive
  have hA : P.first.value z = a*V := h.first.symm
  have hU : P.slack.value z = U*V^2 := h.slack
  have hx := hz 3
  have hy := hz 4
  have hw := hz 5
  have hX : 0 < X := add_pos_of_pos_of_nonneg zero_lt_one hx
  have hY : 0 < Y := add_pos_of_pos_of_nonneg zero_lt_one hy
  have hZ : 0 < Z := add_pos_of_pos_of_nonneg zero_lt_one hw
  fin_cases q
  · change E*Y = z 4 ∧ D*(E+a)*X = 1 ∧ F = z 5 at hn
    obtain ⟨hE,hD,hF⟩ := hn
    let L := P.first.value z*Y+V*z 4
    have hL : 0 < L := by
      dsimp only [L]
      rw [hA]
      positivity
    have hLeq : L = V*Y*(E+a) := by
      dsimp only [L]
      rw [hA,← hE]
      ring
    refine ⟨⟨fun i => ?_,fun i => ?_⟩,?_⟩
    · rw [denominator_value]
      fin_cases i
      · exact hV
      · exact hV
      · exact hV
      · exact mul_pos (mul_pos hV hL) hX
      · exact mul_pos (pow_pos hV _) hY
      · exact pow_pos hV _
    · rw [denominator_value,numerator_value]
      fin_cases i
      · exact h.first
      · exact h.second
      · exact h.third
      · change x 3*(V*L*X) = P.slack.value z*Y
        rw [hd,hU,hLeq]
        calc
          _ = (U*V^2*Y)*(D*(E+a)*X) := by ring
          _ = _ := by rw [hD,mul_one]
      · change x 4*(V^2*Y) = P.slack.value z*z 4
        rw [he,hU,← hE]
        ring
      · change x 5*V^2 = P.slack.value z*z 5
        rw [hf,hU,hF]
        ring
    · rw [clearing_value]
      change 0 < V^12*Y^3*X^3*L^3
      positivity
  · change E*Y = z 4 ∧ D*(E+a) = X ∧ 0 < z 3 ∧ F*z 3*Z = (1+D)*(1+E+a)*z 5 at hn
    obtain ⟨hE,hD,hx',hF⟩ := hn
    let L := P.first.value z*Y+V*z 4
    have hL : 0 < L := by
      dsimp only [L]
      rw [hA]
      positivity
    have hLeq : L = V*Y*(E+a) := by
      dsimp only [L]
      rw [hA,← hE]
      ring
    have hT : L+X*V*Y = V*Y*(E+a)*(1+D) := by rw [hLeq,← hD]; ring
    have hR : V*Y+L = V*Y*(1+E+a) := by rw [hLeq]; ring
    refine ⟨⟨fun i => ?_,fun i => ?_⟩,?_⟩
    · rw [denominator_value]
      fin_cases i
      · exact hV
      · exact hV
      · exact hV
      · exact mul_pos hV hL
      · exact mul_pos (pow_pos hV _) hY
      · change 0 < V^3*L*Y*z 3*Z
        positivity
    · rw [denominator_value,numerator_value]
      fin_cases i
      · exact h.first
      · exact h.second
      · exact h.third
      · change x 3*(V*L) = P.slack.value z*X*Y
        rw [hd,hU,hLeq,← hD]
        ring
      · change x 4*(V^2*Y) = P.slack.value z*z 4
        rw [he,hU,← hE]
        ring
      · change x 5*(V^3*L*Y*z 3*Z) = P.slack.value z*(L+X*V*Y)*(V*Y+L)*z 5
        rw [hf,hU,hT,hR,hLeq]
        calc
          _ = (U*V^4*Y^2*(E+a))*(F*z 3*Z) := by ring
          _ = _ := by rw [hF]; ring
    · rw [clearing_value]
      change 0 < V^14*Y^4*(z 3)^2*Z^2*L^4
      positivity
  · change E = Y ∧ D = Y+z 3 ∧ 0 < D*(E+a)-1 ∧
      F*(D*(E+a)-1)*Z = (1+D)*(1+E+a)*z 5 at hn
    obtain ⟨hE,hD,hW,hF⟩ := hn
    let K := V*(z 3+z 4+z 4*(Y+z 3))+P.first.value z*(Y+z 3)
    let L := V*Y+P.first.value z
    have hLeq : L = V*(E+a) := by dsimp only [L]; rw [hA,← hE]; ring
    have hKeq : K = V*(D*(E+a)-1) := by
      dsimp only [K]
      rw [hA,hD,hE]
      dsimp only [Y]
      ring
    have hK : 0 < K := hKeq.symm ▸ mul_pos hV hW
    refine ⟨⟨fun i => ?_,fun i => ?_⟩,?_⟩
    · rw [denominator_value]
      fin_cases i
      · exact hV
      · exact hV
      · exact hV
      · exact pow_pos hV _
      · exact pow_pos hV _
      · exact mul_pos (mul_pos (pow_pos hV _) hK) hZ
    · rw [denominator_value,numerator_value]
      fin_cases i
      · exact h.first
      · exact h.second
      · exact h.third
      · change x 3*V^2 = P.slack.value z*(Y+z 3)
        rw [hd,hU,← hD]
        ring
      · change x 4*V^2 = P.slack.value z*Y
        rw [he,hU,← hE]
        ring
      · change x 5*(V^2*K*Z) = P.slack.value z*(1+(Y+z 3))*(V+L)*z 5
        rw [hf,hU,← hD,hKeq,hLeq]
        calc
          _ = (U*V^3)*(F*(D*(E+a)-1)*Z) := by ring
          _ = _ := by rw [hF]; ring
    · rw [clearing_value]
      change 0 < V^14*K^2*Z^2
      positivity

end OMA.MDO4.SixPrincipalSingletonCcfRepresentation
