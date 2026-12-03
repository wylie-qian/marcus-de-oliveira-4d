import MDO4.GaleNumeratorSectionSixPeeling0
import MDO4.GaleNumeratorSectionSixPeeling1
import MDO4.GaleNumeratorSectionSixPeeling2
import MDO4.GaleNumeratorSectionSixPeeling3
import MDO4.GaleNumeratorSectionSixPeeling4
import MDO4.GaleNumeratorSectionSixPeeling5
import MDO4.GaleNumeratorSectionSixPeeling6
import MDO4.GaleNumeratorSectionSixPeeling7

/-! The actual six-axis score numerators pass both exact integer comparisons. -/
namespace OMA.MDO4.GaleNumeratorSection.Six.Peeling

theorem comparison_checked (j : Fin 103) (r : Fin 2) : comparisonCheck j r = true := by
  apply allRows_of_groups _ j r
  intro b
  fin_cases b
  · exact group0
  · exact group1
  · exact group2
  · exact group3
  · exact group4
  · exact group5
  · exact group6
  · exact group7

end OMA.MDO4.GaleNumeratorSection.Six.Peeling
