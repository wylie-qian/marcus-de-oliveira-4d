import MDO4.LaurentSection
import MDO4.SixSectionData

/-! A factored harmonic chart for the large first principal coefficient in section 2. -/

namespace OMA.MDO4.SixPrincipalSingletonHarmonicData

open SectionExpression (Expr checkNonnegative)
open FiveChamberCertificate (constant coordinate)

/-- The parameters are the excess of the first principal coefficient over one,
two principal ratios, the harmonic ratio, and the two ratios for the nonprincipal costs. -/
def chart : LaurentSection.Chart 6 6 10 where
  factor := ![.add (constant 1) (coordinate 0),
    .add (.add (constant 1) (coordinate 1)) (coordinate 2),
    coordinate 1, coordinate 2, coordinate 3, .add (constant 1) (coordinate 3),
    coordinate 4, .add (constant 1) (coordinate 4), coordinate 5, .add (constant 1) (coordinate 5)]
  numerator := ![
    ![1,0,0,0,0,0,0,0,0,0], ![0,0,1,0,0,0,0,0,0,0], ![0,0,0,1,0,0,0,0,0,0],
    ![0,0,0,0,1,0,0,1,1,0], ![0,0,0,0,1,0,0,1,0,0], ![0,0,0,0,1,0,0,1,0,0]]
  denominator := ![
    ![0,0,0,0,0,0,0,0,0,0], ![1,1,0,0,0,0,0,0,0,0], ![1,1,0,0,0,0,0,0,0,0],
    ![1,1,0,0,0,1,0,0,0,1], ![1,1,0,0,0,1,0,0,0,1], ![1,1,0,0,0,1,1,0,0,0]]

/-- Componentwise minimal clearing exponents for the section's monomials. -/
def clearing : Fin 10 → ℕ := ![7,7,0,0,0,7,2,0,0,6]

/-- The denominator-cleared polynomial with no expanded coefficient table. -/
def numerator : Expr 6 := LaurentSection.cleared chart clearing (SixSectionData.terms 2)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem term_bound : ∀ t ∈ SixSectionData.terms 2, LaurentSection.termBound chart clearing t := by
  have h : (SixSectionData.terms 2).all (fun t => decide (LaurentSection.termBound chart clearing t)) = true := by
    decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using h

set_option Elab.async false in
set_option maxRecDepth 96000 in
set_option maxHeartbeats 0 in
/-- Packed coefficient signs of the actual 408-term section on the harmonic chart. -/
theorem signs : checkNonnegative 35 numerator = true := by decide +kernel

end OMA.MDO4.SixPrincipalSingletonHarmonicData
