import MDO4.GaleNumeratorSectionFast
import MDO4.SixSectionData

/-! The four exact integer comparisons for the six-axis section at row 34. -/
namespace OMA.MDO4.GaleNumeratorSection.Row34

open scoped Matrix

def axes : Fin 6 → Fin 13 := ![0,1,3,7,9,11]

def terms : List (SectionPolynomial.Term 6) := SixSectionData.terms 34

theorem axes_eq : (SixSectionData.axes 34 : Fin 6 → Fin 13) = axes := by
  funext i
  revert i
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem degree_check : fitsDegree terms = true := by decide +kernel

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
theorem mass_check : (sectionNumerator axes).mass + (comparison axes terms).mass < 2^68 := by
  rw [← fastMass_eq]
  decide +kernel

set_option maxRecDepth 36000
set_option maxHeartbeats 0

theorem cross₀ : fastCheck axes terms ![2421,1924,130,91,2222,600,0] 68 = true := by
  decide +kernel

theorem cross₁ : fastCheck axes terms ![761,2267,34,2485,1053,2329,0] 68 = true := by
  decide +kernel

theorem cross₂ : fastCheck axes terms ![1129,2500,2217,1057,1998,183,0] 68 = true := by
  decide +kernel

theorem cross₃ : fastCheck axes terms ![182,1441,2366,1193,870,1711,0] 68 = true := by
  decide +kernel

end OMA.MDO4.GaleNumeratorSection.Row34
