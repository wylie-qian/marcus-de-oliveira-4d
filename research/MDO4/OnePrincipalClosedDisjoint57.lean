import MDO4.CompactGeneratorProducts
import MDO4.CompactBudgetCosts
import MDO4.PrincipalDense85Donors
import MDO4.OnePrincipalClosedLowerFactors
import MDO4.OnePrincipalFractionalFactor37
import MDO4.CompactChamberTable
import MDO4.FiveChamberGenerators
import MDO4.PrincipalCrossedGroups
import MDO4.PrincipalCrossedSectionChecks

/-! Disjoint unitary cost inequalities and a common five-axis factor give strict positivity on section 57. -/
namespace OMA.MDO4.OnePrincipalClosedDisjoint57

open scoped Matrix
open SectionExpression (Expr)
open CompactChamberTable FiveChamberGenerators
open SectionFactorBudget (PositiveOnBudget)
open SixSectionData (axes terms)
open BudgetSymmetry (BudgetOn)
open GaleNumeratorSection.Six (boundsCheck)
open GaleNumeratorSection.Six.Peeling (comparisonCheck)
open PrincipalCrossedCover (code inClosed)
open PrincipalCrossedGroups (RawBudget rowCodes closed_of_rows raw_of_budget)
open SectionSupportTable (activeSet)

set_option Elab.async false
set_option maxRecDepth 140000
set_option maxHeartbeats 0

open CheckedGenerator (Spec Donor)
open CompactBudgetCosts

private def donor9 : Donor 3 := ⟨TripleSectionData.axes 13, PrincipalDense85Donors.divisor86⟩
private def donor10 : Donor 4 := ⟨FourSectionData.axes 14, OnePrincipalClosedLowerFactors.F4.factor⟩
private def donor11 : Donor 4 := ⟨FourSectionData.axes 28, PrincipalDense85Donors.divisor87⟩
private def donor14 : Donor 5 := ⟨FiveSectionData.axes 37, OnePrincipalFractionalFactor37.factor⟩
private def donor33 : Donor 4 := ⟨FourSectionData.axes 17, OnePrincipalClosedLowerFactors.F33.factor⟩
private def donor37 : Donor 4 := ⟨FourSectionData.axes 36, OnePrincipalClosedLowerFactors.F5.factor⟩

private def atoms : Fin 28 → Spec 6 := ![
    .square 1 2 1 1,
    .square 4 5 1 1,
    .dcf 16 ![0,3,5],
    .dff 0 ![0,4,5],
    shiftedCCFSpec false ![0,1,2,4],
    shiftedCCFSpec true ![0,1,2,4],
    .lift 0 ![0,4,5] donor9,
    .lift 0 ![0,1,2,4] donor10,
    .lift 0 ![0,1,4,5] donor11,
    .lift 6 ![0,2,4,5] donor11,
    .lift 16 ![0,3,5,4] donor11,
    .lift 0 ![0,1,2,4,5] donor14,
    disjointSpec 4 5 id,
    disjointSpec 3 5 id,
    .square 0 1 1 1,
    .ccf 0 ![4,1,2],
    .square 0 2 1 1,
    .lift 12 ![3,1,2,4] donor37,
    .dcf 0 ![0,1,4],
    shiftedDFFSpec 1 false id,
    .dcf 6 ![0,2,4],
    shiftedDFFSpec 0 false id,
    mergedSpec ![0,1,2,4],
    disjointSpec 1 1 id,
    .lift 0 ![0,1,3,4] donor33,
    .lift 6 ![0,2,3,4] donor33,
    .lift 16 ![0,3,1,5] donor33,
    .lift 17 ![0,3,2,5] donor33]

private def products : Fin 45 → CompactGeneratorProducts.Product 28 :=
  ![⟨0, []⟩,⟨1, []⟩,⟨2, []⟩,⟨3, []⟩,⟨4, []⟩,⟨5, []⟩,⟨6, []⟩,⟨7, []⟩,⟨8, []⟩,⟨9, []⟩,⟨10, []⟩,⟨11, []⟩,⟨12, []⟩,⟨13, []⟩,⟨14, [1]⟩,⟨14, [15]⟩,⟨16, [1]⟩,⟨16, [15]⟩,⟨0, [15]⟩,⟨0, [17]⟩,⟨18, [19]⟩,⟨20, [21]⟩,⟨2, [3]⟩,⟨2, [15]⟩,⟨2, [17]⟩,⟨2, [13]⟩,⟨3, [15]⟩,⟨3, [22]⟩,⟨3, [23]⟩,⟨15, [15]⟩,⟨15, [22]⟩,⟨15, [24]⟩,⟨15, [25]⟩,⟨15, [26]⟩,⟨15, [27]⟩,⟨15, [17]⟩,⟨15, [13]⟩,⟨24, [17]⟩,⟨25, [17]⟩,⟨26, [17]⟩,⟨27, [17]⟩,⟨17, [17]⟩,⟨17, [23]⟩,⟨17, [12]⟩,⟨17, [13]⟩]

private def certificate : Certificate 6 45 :=
  ⟨terms 57, constTable 9500969520000,
   ![[⟨1017961020000, ![1,0,0,2,0,2]⟩, ⟨1633697280000, ![1,1,1,1,2,1]⟩],
    [⟨125045268000, ![0,3,3,1,0,0]⟩],
    [⟨4599675720000, ![0,0,1,1,0,1]⟩, ⟨4599675720000, ![0,1,0,1,0,1]⟩],
    [⟨150809040000, ![0,1,1,1,1,1]⟩, ⟨9500969520000, ![1,0,0,1,1,1]⟩],
    [⟨1244463546000, ![0,1,2,1,1,0]⟩, ⟨928416036000, ![0,2,1,1,1,0]⟩, ⟨2252809536000, ![0,2,2,1,1,0]⟩],
    [⟨928416036000, ![0,1,2,1,1,0]⟩, ⟨1244463546000, ![0,2,1,1,1,0]⟩, ⟨2252809536000, ![0,2,2,1,1,0]⟩],
    [⟨4901293800000, ![0,0,1,1,1,1]⟩, ⟨4901293800000, ![0,1,0,1,1,1]⟩, ⟨9350160480000, ![0,1,1,1,1,1]⟩],
    [⟨173861652000, ![0,0,0,1,0,0]⟩, ⟨326574114000, ![0,0,1,1,0,1]⟩, ⟨326574114000, ![0,1,0,1,0,1]⟩],
    [⟨4599675720000, ![0,0,1,1,0,1]⟩],
    [⟨4599675720000, ![0,1,0,1,0,1]⟩],
    [⟨4901293800000, ![0,0,1,1,0,0]⟩, ⟨4901293800000, ![0,1,0,1,0,0]⟩, ⟨75404520000, ![0,1,1,1,0,0]⟩],
    [⟨9500969520000, ![0,0,0,0,0,0]⟩, ⟨9500969520000, ![0,0,0,0,0,1]⟩, ⟨11255958060000, ![0,0,0,1,0,0]⟩, ⟨9500969520000, ![0,0,1,0,0,0]⟩, ⟨9500969520000, ![0,0,1,0,0,1]⟩, ⟨18073523004000, ![0,0,1,1,0,0]⟩, ⟨2116300386000, ![0,0,1,2,0,0]⟩, ⟨9500969520000, ![0,1,0,0,0,0]⟩, ⟨9500969520000, ![0,1,0,0,0,1]⟩, ⟨18073523004000, ![0,1,0,1,0,0]⟩, ⟨2116300386000, ![0,1,0,2,0,0]⟩, ⟨9500969520000, ![0,1,1,0,0,0]⟩, ⟨9500969520000, ![0,1,1,0,0,1]⟩, ⟨18751848504000, ![0,1,1,1,0,0]⟩],
    [⟨155063460000, ![0,0,0,1,1,0]⟩, ⟨131957910000, ![0,0,2,1,0,1]⟩, ⟨918992587500, ![0,1,1,1,0,1]⟩, ⟨646397256000, ![0,1,1,1,1,0]⟩, ⟨13792715400, ![0,1,1,2,0,0]⟩, ⟨115040502375, ![0,1,1,2,1,0]⟩, ⟨290804384760, ![0,1,2,1,0,0]⟩, ⟨105566328000, ![0,1,2,1,0,1]⟩, ⟨500804482740, ![0,1,2,1,1,0]⟩, ⟨131957910000, ![0,2,0,1,0,1]⟩, ⟨290804384760, ![0,2,1,1,0,0]⟩, ⟨158349492000, ![0,2,1,1,0,1]⟩, ⟨500804482740, ![0,2,1,1,1,0]⟩, ⟨456291685800, ![0,2,2,1,0,0]⟩, ⟨703497378750, ![1,0,0,1,1,0]⟩, ⟨387299049000, ![1,0,0,2,1,0]⟩, ⟨593810595000, ![1,0,1,1,0,1]⟩, ⟨535784592750, ![1,0,1,1,1,0]⟩, ⟨333576309600, ![1,0,1,2,0,1]⟩, ⟨27011953293, ![1,0,1,2,1,0]⟩, ⟨105256820832, ![1,0,2,1,1,0]⟩, ⟨593810595000, ![1,1,0,1,0,1]⟩, ⟨535784592750, ![1,1,0,1,1,0]⟩, ⟨9736034400, ![1,1,0,2,0,1]⟩, ⟨27011953293, ![1,1,0,2,1,0]⟩, ⟨593810595000, ![1,1,1,1,0,1]⟩, ⟨440821835043, ![1,1,1,1,1,0]⟩, ⟨105256820832, ![1,2,0,1,1,0]⟩],
    [⟨610894867200, ![0,0,1,1,0,1]⟩, ⟨1042681900800, ![0,1,0,1,0,1]⟩],
    [⟨363443595000, ![0,1,2,1,0,0]⟩],
    [⟨1063882134000, ![0,0,2,1,1,0]⟩],
    [⟨363443595000, ![0,2,1,1,0,0]⟩],
    [⟨1063882134000, ![0,2,0,1,1,0]⟩],
    [⟨601841922000, ![1,0,0,2,1,0]⟩],
    [⟨2111326560000, ![1,0,0,1,0,2]⟩],
    [⟨1170998556000, ![0,1,1,1,0,0]⟩],
    [⟨1170998556000, ![0,1,1,1,0,0]⟩],
    [⟨9500969520000, ![0,0,0,1,0,0]⟩],
    [⟨5863446352320, ![0,0,0,2,0,0]⟩],
    [⟨3637523167680, ![0,0,0,1,0,0]⟩, ⟨3146305260000, ![0,0,0,1,1,0]⟩],
    [⟨444768412800, ![0,0,1,1,0,0]⟩, ⟨12981379200, ![0,1,0,1,0,0]⟩],
    [⟨3894394476000, ![0,0,0,1,0,0]⟩],
    [⟨1370571144000, ![0,0,0,1,0,0]⟩],
    [⟨9500969520000, ![0,0,0,1,0,0]⟩],
    [⟨1336112280000, ![0,0,0,1,0,0]⟩],
    [⟨1063882134000, ![1,0,1,1,0,0]⟩, ⟨1063882134000, ![1,1,0,1,0,0]⟩],
    [⟨928416036000, ![0,1,0,1,0,0]⟩],
    [⟨928416036000, ![0,0,1,1,0,0]⟩],
    [⟨1358044932000, ![0,0,1,1,1,0]⟩],
    [⟨1358044932000, ![0,1,0,1,1,0]⟩],
    [⟨657983640000, ![0,0,0,1,0,0]⟩],
    [⟨399499472320, ![0,0,1,1,0,0]⟩, ⟨399499472320, ![0,1,0,1,0,0]⟩],
    [⟨125045268000, ![0,1,1,1,0,0]⟩],
    [⟨125045268000, ![0,1,1,1,0,0]⟩],
    [⟨877494270000, ![0,0,0,1,1,0]⟩, ⟨125045268000, ![0,1,1,1,0,0]⟩],
    [⟨877494270000, ![0,0,0,1,1,0]⟩, ⟨125045268000, ![0,1,1,1,0,0]⟩],
    [⟨1809435987000, ![0,0,1,1,0,0]⟩, ⟨1809435987000, ![0,1,0,1,0,0]⟩, ⟨6508338072000, ![0,1,1,1,0,0]⟩],
    [⟨4599675720000, ![0,0,0,1,0,0]⟩],
    [⟨2103874440, ![0,0,1,1,0,0]⟩, ⟨2103874440, ![0,1,0,1,0,0]⟩],
    [⟨305557466880, ![0,0,1,1,0,0]⟩, ⟨305557466880, ![0,1,0,1,0,0]⟩]], [], 0, ![2,3,3,3,2,2], 60⟩

private theorem checked : CompactGeneratorProducts.check (axes 57) atoms products certificate = true := by
  decide +kernel

/-- The signed numerator is strictly positive throughout the unitary budget on this closed section. -/
theorem row57_pos : PositiveOnBudget (axes 57) (terms 57) :=
  CompactGeneratorProducts.section_pos (axes 57) atoms products certificate checked
    ⟨shiftedCCF_proof (axes 57) false 0 ![0,1,2,4] (by decide +kernel),
     shiftedCCF_proof (axes 57) true 0 ![0,1,2,4] (by decide +kernel),
     PrincipalDense85Donors.divisor86_pos,
     OnePrincipalClosedLowerFactors.F4.factor_pos,
     PrincipalDense85Donors.divisor87_pos,
     PrincipalDense85Donors.divisor87_pos,
     PrincipalDense85Donors.divisor87_pos,
     OnePrincipalFractionalFactor37.factor_pos,
     disjoint_proof (axes 57) 4 5 (by decide +kernel) (by decide +kernel) 0 id (by decide +kernel),
     disjoint_proof (axes 57) 3 5 (by decide +kernel) (by decide +kernel) 0 id (by decide +kernel),
     OnePrincipalClosedLowerFactors.F5.factor_pos,
     shiftedDFF_proof (axes 57) 1 false 0 id (by decide +kernel),
     shiftedDFF_proof (axes 57) 0 false 0 id (by decide +kernel),
     merged_proof (axes 57) 0 ![0,1,2,4] (by decide +kernel),
     disjoint_proof (axes 57) 1 1 (by decide +kernel) (by decide +kernel) 0 id (by decide +kernel),
     OnePrincipalClosedLowerFactors.F33.factor_pos,
     OnePrincipalClosedLowerFactors.F33.factor_pos,
     OnePrincipalClosedLowerFactors.F33.factor_pos,
     OnePrincipalClosedLowerFactors.F33.factor_pos,
     True.intro⟩

private def rows : List (Fin 103) := [57]
private def indices : Fin 1 → Fin 103 := ![57]
private theorem row_codes : rowCodes rows = [5004] := by decide +kernel
private theorem bounds (r : Fin 1) : boundsCheck (indices r) = true := by
  fin_cases r
  decide +kernel
private theorem comparison (r : Fin 1) (a : Fin 2) : comparisonCheck (indices r) a = true := by
  fin_cases r
  fin_cases a <;> decide +kernel

private theorem checked_faces (j : Fin 103) (hj : j ∈ rows) (S : Finset (Fin 13))
    (hS : S ⊆ activeSet (axes j)) : BudgetOn S := by
  have eqn : j = 57 := List.mem_singleton.mp hj
  subst j
  exact PrincipalCrossedSectionChecks.closed 57 (bounds 0) (comparison 0) row57_pos hS

theorem budget : RawBudget (fun S => inClosed (code S) [5004]) :=
  raw_of_budget _ fun _ h => closed_of_rows rows checked_faces (row_codes.symm ▸ h)

end OMA.MDO4.OnePrincipalClosedDisjoint57
