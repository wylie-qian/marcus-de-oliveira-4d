import MDO4.PrincipalPairClosed
import MDO4.GaleNumeratorBudget
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GalePeelingCheck
import MDO4.CompactBudgetCosts
import MDO4.TripleSectionData
import MDO4.FourSectionData
import MDO4.FiveSectionData

/-! Closed canonical sections 93 and 94 from certified CCF and CFF donors. -/
namespace OMA.MDO4.ManySingletonClosed

open scoped Matrix
open SixSectionData (axes terms)
open SectionFactorBudget (PositiveOnBudget)
open CompactChamberTable (Certificate constTable)
open SectionPolynomial (Term)
open CheckedGenerator CompactBudgetCosts
open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0

def divisor3 : List (Term 3) := [⟨1, ![0, 0, 0]⟩,
    ⟨1, ![0, 0, 1]⟩,
    ⟨1, ![0, 1, 0]⟩,
    ⟨1, ![1, 0, 0]⟩,
    ⟨1, ![1, 1, 0]⟩,
    ⟨-1, ![1, 1, 1]⟩]

private def donorGenerators3 : Fin 1 → Spec 3 :=
  ![.ccf 0 ![2,0,1]]

private def donorCertificate3 : Certificate 3 1 :=
  ⟨divisor3, [⟨1, ![0,0,0]⟩],
   ![[⟨1, ![0,0,0]⟩]], [], 0, ![1,1,1], 32⟩

private theorem donorChecked3 : check (TripleSectionData.axes 15) donorGenerators3 donorCertificate3 = true := by
  decide +kernel

private theorem divisor3_pos : PositiveOnBudget (TripleSectionData.axes 15) divisor3 :=
  section_pos (TripleSectionData.axes 15) donorGenerators3 donorCertificate3 donorChecked3
    True.intro

def divisor5 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0]⟩,
    ⟨-1, ![0, 1, 1, 1]⟩,
    ⟨1, ![1, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 1, 0]⟩,
    ⟨1, ![1, 1, 0, 0]⟩,
    ⟨1, ![1, 1, 1, 0]⟩]

private def donorGenerators5 : Fin 1 → Spec 4 :=
  ![.ccf 8 ![3,1,2]]

private def donorCertificate5 : Certificate 4 1 :=
  ⟨divisor5, [⟨1, ![0,0,0,0]⟩],
   ![[⟨1, ![0,0,0,0]⟩]], [], 0, ![1,1,1,1], 32⟩

private theorem donorChecked5 : check (FourSectionData.axes 36) donorGenerators5 donorCertificate5 = true := by
  decide +kernel

private theorem divisor5_pos : PositiveOnBudget (FourSectionData.axes 36) divisor5 :=
  section_pos (FourSectionData.axes 36) donorGenerators5 donorCertificate5 donorChecked5
    True.intro

def divisor11 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 1]⟩,
    ⟨1, ![0, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0]⟩,
    ⟨2, ![1, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 1, 0]⟩,
    ⟨1, ![1, 0, 1, 1]⟩,
    ⟨2, ![1, 1, 0, 0]⟩,
    ⟨-1, ![1, 1, 0, 1]⟩,
    ⟨1, ![1, 1, 1, 0]⟩,
    ⟨-1, ![1, 1, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 0]⟩,
    ⟨1, ![2, 0, 1, 1]⟩,
    ⟨1, ![2, 1, 0, 0]⟩,
    ⟨-1, ![2, 1, 0, 1]⟩]

private def donorGenerators11 : Fin 1 → Spec 4 :=
  ![.ccf 0 ![3,0,1]]

private def donorCertificate11 : Certificate 4 1 :=
  ⟨divisor11, [⟨1, ![0,0,0,0]⟩],
   ![[⟨1, ![0,0,0,0]⟩, ⟨1, ![0,0,1,0]⟩, ⟨1, ![1,0,0,0]⟩]], [], 0, ![2,1,1,1], 32⟩

private theorem donorChecked11 : check (FourSectionData.axes 37) donorGenerators11 donorCertificate11 = true := by
  decide +kernel

private theorem divisor11_pos : PositiveOnBudget (FourSectionData.axes 37) divisor11 :=
  section_pos (FourSectionData.axes 37) donorGenerators11 donorCertificate11 donorChecked11
    True.intro

def divisor12 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨2, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 0, 2]⟩,
    ⟨2, ![0, 0, 0, 1, 0]⟩,
    ⟨4, ![0, 0, 0, 1, 1]⟩,
    ⟨2, ![0, 0, 0, 1, 2]⟩,
    ⟨1, ![0, 0, 0, 2, 0]⟩,
    ⟨2, ![0, 0, 0, 2, 1]⟩,
    ⟨1, ![0, 0, 0, 2, 2]⟩,
    ⟨2, ![0, 0, 1, 0, 0]⟩,
    ⟨4, ![0, 0, 1, 0, 1]⟩,
    ⟨2, ![0, 0, 1, 0, 2]⟩,
    ⟨4, ![0, 0, 1, 1, 0]⟩,
    ⟨8, ![0, 0, 1, 1, 1]⟩,
    ⟨4, ![0, 0, 1, 1, 2]⟩,
    ⟨2, ![0, 0, 1, 2, 0]⟩,
    ⟨4, ![0, 0, 1, 2, 1]⟩,
    ⟨2, ![0, 0, 1, 2, 2]⟩,
    ⟨1, ![0, 0, 2, 0, 0]⟩,
    ⟨2, ![0, 0, 2, 0, 1]⟩,
    ⟨1, ![0, 0, 2, 0, 2]⟩,
    ⟨2, ![0, 0, 2, 1, 0]⟩,
    ⟨4, ![0, 0, 2, 1, 1]⟩,
    ⟨2, ![0, 0, 2, 1, 2]⟩,
    ⟨1, ![0, 0, 2, 2, 0]⟩,
    ⟨2, ![0, 0, 2, 2, 1]⟩,
    ⟨1, ![0, 0, 2, 2, 2]⟩,
    ⟨2, ![0, 1, 0, 0, 0]⟩,
    ⟨4, ![0, 1, 0, 0, 1]⟩,
    ⟨2, ![0, 1, 0, 0, 2]⟩,
    ⟨2, ![0, 1, 0, 1, 0]⟩,
    ⟨4, ![0, 1, 0, 1, 1]⟩,
    ⟨2, ![0, 1, 0, 1, 2]⟩,
    ⟨4, ![0, 1, 1, 0, 0]⟩,
    ⟨8, ![0, 1, 1, 0, 1]⟩,
    ⟨4, ![0, 1, 1, 0, 2]⟩,
    ⟨4, ![0, 1, 1, 1, 0]⟩,
    ⟨8, ![0, 1, 1, 1, 1]⟩,
    ⟨4, ![0, 1, 1, 1, 2]⟩,
    ⟨2, ![0, 1, 2, 0, 0]⟩,
    ⟨4, ![0, 1, 2, 0, 1]⟩,
    ⟨2, ![0, 1, 2, 0, 2]⟩,
    ⟨2, ![0, 1, 2, 1, 0]⟩,
    ⟨4, ![0, 1, 2, 1, 1]⟩,
    ⟨2, ![0, 1, 2, 1, 2]⟩,
    ⟨1, ![0, 2, 0, 0, 0]⟩,
    ⟨2, ![0, 2, 0, 0, 1]⟩,
    ⟨1, ![0, 2, 0, 0, 2]⟩,
    ⟨2, ![0, 2, 1, 0, 0]⟩,
    ⟨4, ![0, 2, 1, 0, 1]⟩,
    ⟨2, ![0, 2, 1, 0, 2]⟩,
    ⟨1, ![0, 2, 2, 0, 0]⟩,
    ⟨2, ![0, 2, 2, 0, 1]⟩,
    ⟨1, ![0, 2, 2, 0, 2]⟩,
    ⟨3, ![1, 0, 0, 0, 0]⟩,
    ⟨4, ![1, 0, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 0, 2]⟩,
    ⟨4, ![1, 0, 0, 1, 0]⟩,
    ⟨6, ![1, 0, 0, 1, 1]⟩,
    ⟨2, ![1, 0, 0, 1, 2]⟩,
    ⟨1, ![1, 0, 0, 2, 0]⟩,
    ⟨2, ![1, 0, 0, 2, 1]⟩,
    ⟨1, ![1, 0, 0, 2, 2]⟩,
    ⟨4, ![1, 0, 1, 0, 0]⟩,
    ⟨6, ![1, 0, 1, 0, 1]⟩,
    ⟨2, ![1, 0, 1, 0, 2]⟩,
    ⟨6, ![1, 0, 1, 1, 0]⟩,
    ⟨12, ![1, 0, 1, 1, 1]⟩,
    ⟨6, ![1, 0, 1, 1, 2]⟩,
    ⟨2, ![1, 0, 1, 2, 0]⟩,
    ⟨6, ![1, 0, 1, 2, 1]⟩,
    ⟨4, ![1, 0, 1, 2, 2]⟩,
    ⟨1, ![1, 0, 2, 0, 0]⟩,
    ⟨2, ![1, 0, 2, 0, 1]⟩,
    ⟨1, ![1, 0, 2, 0, 2]⟩,
    ⟨2, ![1, 0, 2, 1, 0]⟩,
    ⟨6, ![1, 0, 2, 1, 1]⟩,
    ⟨4, ![1, 0, 2, 1, 2]⟩,
    ⟨1, ![1, 0, 2, 2, 0]⟩,
    ⟨4, ![1, 0, 2, 2, 1]⟩,
    ⟨3, ![1, 0, 2, 2, 2]⟩,
    ⟨6, ![1, 1, 0, 0, 0]⟩,
    ⟨8, ![1, 1, 0, 0, 1]⟩,
    ⟨2, ![1, 1, 0, 0, 2]⟩,
    ⟨3, ![1, 1, 0, 1, 0]⟩,
    ⟨4, ![1, 1, 0, 1, 1]⟩,
    ⟨1, ![1, 1, 0, 1, 2]⟩,
    ⟨-1, ![1, 1, 0, 2, 0]⟩,
    ⟨-2, ![1, 1, 0, 2, 1]⟩,
    ⟨-1, ![1, 1, 0, 2, 2]⟩,
    ⟨8, ![1, 1, 1, 0, 0]⟩,
    ⟨12, ![1, 1, 1, 0, 1]⟩,
    ⟨4, ![1, 1, 1, 0, 2]⟩,
    ⟨4, ![1, 1, 1, 1, 0]⟩,
    ⟨8, ![1, 1, 1, 1, 1]⟩,
    ⟨4, ![1, 1, 1, 1, 2]⟩,
    ⟨-2, ![1, 1, 1, 2, 0]⟩,
    ⟨-4, ![1, 1, 1, 2, 1]⟩,
    ⟨-2, ![1, 1, 1, 2, 2]⟩,
    ⟨2, ![1, 1, 2, 0, 0]⟩,
    ⟨4, ![1, 1, 2, 0, 1]⟩,
    ⟨2, ![1, 1, 2, 0, 2]⟩,
    ⟨1, ![1, 1, 2, 1, 0]⟩,
    ⟨4, ![1, 1, 2, 1, 1]⟩,
    ⟨3, ![1, 1, 2, 1, 2]⟩,
    ⟨-1, ![1, 1, 2, 2, 0]⟩,
    ⟨-2, ![1, 1, 2, 2, 1]⟩,
    ⟨-1, ![1, 1, 2, 2, 2]⟩,
    ⟨3, ![1, 2, 0, 0, 0]⟩,
    ⟨4, ![1, 2, 0, 0, 1]⟩,
    ⟨1, ![1, 2, 0, 0, 2]⟩,
    ⟨-1, ![1, 2, 0, 1, 0]⟩,
    ⟨-2, ![1, 2, 0, 1, 1]⟩,
    ⟨-1, ![1, 2, 0, 1, 2]⟩,
    ⟨4, ![1, 2, 1, 0, 0]⟩,
    ⟨6, ![1, 2, 1, 0, 1]⟩,
    ⟨2, ![1, 2, 1, 0, 2]⟩,
    ⟨-2, ![1, 2, 1, 1, 0]⟩,
    ⟨-4, ![1, 2, 1, 1, 1]⟩,
    ⟨-2, ![1, 2, 1, 1, 2]⟩,
    ⟨1, ![1, 2, 2, 0, 0]⟩,
    ⟨2, ![1, 2, 2, 0, 1]⟩,
    ⟨1, ![1, 2, 2, 0, 2]⟩,
    ⟨-1, ![1, 2, 2, 1, 0]⟩,
    ⟨-2, ![1, 2, 2, 1, 1]⟩,
    ⟨-1, ![1, 2, 2, 1, 2]⟩,
    ⟨3, ![2, 0, 0, 0, 0]⟩,
    ⟨2, ![2, 0, 0, 0, 1]⟩,
    ⟨2, ![2, 0, 0, 1, 0]⟩,
    ⟨3, ![2, 0, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 0, 1, 2]⟩,
    ⟨1, ![2, 0, 0, 2, 1]⟩,
    ⟨1, ![2, 0, 0, 2, 2]⟩,
    ⟨2, ![2, 0, 1, 0, 0]⟩,
    ⟨3, ![2, 0, 1, 0, 1]⟩,
    ⟨1, ![2, 0, 1, 0, 2]⟩,
    ⟨3, ![2, 0, 1, 1, 0]⟩,
    ⟨6, ![2, 0, 1, 1, 1]⟩,
    ⟨1, ![2, 0, 1, 1, 2]⟩,
    ⟨1, ![2, 0, 1, 2, 0]⟩,
    ⟨1, ![2, 0, 1, 2, 1]⟩,
    ⟨1, ![2, 0, 2, 0, 1]⟩,
    ⟨1, ![2, 0, 2, 0, 2]⟩,
    ⟨1, ![2, 0, 2, 1, 0]⟩,
    ⟨1, ![2, 0, 2, 1, 1]⟩,
    ⟨1, ![2, 0, 2, 2, 0]⟩,
    ⟨6, ![2, 1, 0, 0, 0]⟩,
    ⟨4, ![2, 1, 0, 0, 1]⟩,
    ⟨1, ![2, 1, 0, 1, 1]⟩,
    ⟨1, ![2, 1, 0, 1, 2]⟩,
    ⟨-1, ![2, 1, 0, 2, 0]⟩,
    ⟨-1, ![2, 1, 0, 2, 1]⟩,
    ⟨4, ![2, 1, 1, 0, 0]⟩,
    ⟨5, ![2, 1, 1, 0, 1]⟩,
    ⟨1, ![2, 1, 1, 0, 2]⟩,
    ⟨1, ![2, 1, 1, 1, 0]⟩,
    ⟨4, ![2, 1, 1, 1, 1]⟩,
    ⟨1, ![2, 1, 1, 1, 2]⟩,
    ⟨-1, ![2, 1, 1, 2, 0]⟩,
    ⟨-1, ![2, 1, 1, 2, 1]⟩,
    ⟨1, ![2, 1, 2, 0, 1]⟩,
    ⟨1, ![2, 1, 2, 0, 2]⟩,
    ⟨1, ![2, 1, 2, 1, 0]⟩,
    ⟨1, ![2, 1, 2, 1, 1]⟩,
    ⟨3, ![2, 2, 0, 0, 0]⟩,
    ⟨2, ![2, 2, 0, 0, 1]⟩,
    ⟨-2, ![2, 2, 0, 1, 0]⟩,
    ⟨-2, ![2, 2, 0, 1, 1]⟩,
    ⟨2, ![2, 2, 1, 0, 0]⟩,
    ⟨2, ![2, 2, 1, 0, 1]⟩,
    ⟨-2, ![2, 2, 1, 1, 0]⟩,
    ⟨-2, ![2, 2, 1, 1, 1]⟩,
    ⟨1, ![3, 0, 0, 0, 0]⟩,
    ⟨1, ![3, 0, 0, 1, 1]⟩,
    ⟨1, ![3, 0, 1, 0, 1]⟩,
    ⟨1, ![3, 0, 1, 1, 0]⟩,
    ⟨2, ![3, 1, 0, 0, 0]⟩,
    ⟨-1, ![3, 1, 0, 1, 0]⟩,
    ⟨1, ![3, 1, 0, 1, 1]⟩,
    ⟨1, ![3, 1, 1, 0, 1]⟩,
    ⟨1, ![3, 1, 1, 1, 0]⟩,
    ⟨1, ![3, 2, 0, 0, 0]⟩,
    ⟨-1, ![3, 2, 0, 1, 0]⟩]

private def donorGenerators12 : Fin 11 → Spec 5 :=
  ![.ccf 0 ![3,0,1],.product (.product (.ccf 0 ![3,0,1]) (.ccf 0 ![3,0,1])) (cffSpec false ![0,4,2]),.product (.ccf 0 ![3,0,1]) (cffSpec false ![0,3,4]),.product (.ccf 0 ![3,0,1]) (cffSpec false ![0,3,2]),.product (.product (.ccf 0 ![3,0,1]) (cffSpec false ![0,3,2])) (cffSpec false ![0,4,2]),.product (.ccf 0 ![3,0,1]) (cffSpec false ![0,4,2]),.product (.product (.ccf 0 ![3,0,1]) (cffSpec false ![0,4,2])) (cffSpec false ![0,4,2]),.product (.ccf 0 ![3,0,1]) (cffSpec true ![0,3,4]),.product (.ccf 0 ![3,0,1]) (cffSpec true ![0,3,2]),.product (.ccf 0 ![3,0,1]) (cffSpec true ![0,4,2]),.square 2 4 1 1]

private def donorCertificate12 : Certificate 5 11 :=
  ⟨divisor12, [⟨12, ![0,0,0,0,0]⟩],
   ![[⟨12, ![1,0,0,1,1]⟩, ⟨12, ![1,0,0,1,2]⟩, ⟨4, ![1,0,1,0,2]⟩, ⟨12, ![1,0,1,1,0]⟩, ⟨68, ![1,0,1,1,1]⟩, ⟨9, ![1,0,1,1,2]⟩, ⟨12, ![1,0,2,1,0]⟩, ⟨3, ![1,0,2,1,1]⟩, ⟨12, ![2,0,2,1,2]⟩, ⟨12, ![2,1,2,0,2]⟩],[⟨6, ![0,0,0,0,0]⟩, ⟨6, ![0,0,1,0,1]⟩],[⟨3, ![0,0,1,0,1]⟩, ⟨3, ![1,0,1,0,1]⟩],[⟨1, ![0,0,1,0,1]⟩, ⟨5, ![1,0,1,0,1]⟩],[⟨4, ![0,0,0,0,0]⟩],[⟨10, ![0,0,0,0,1]⟩, ⟨2, ![0,0,0,1,0]⟩, ⟨12, ![0,0,0,1,1]⟩, ⟨6, ![0,0,1,0,0]⟩, ⟨8, ![0,0,1,1,0]⟩, ⟨6, ![0,1,0,0,1]⟩, ⟨6, ![0,1,1,0,0]⟩, ⟨4, ![1,0,1,1,0]⟩, ⟨6, ![1,1,0,1,0]⟩, ⟨12, ![1,1,1,0,1]⟩, ⟨6, ![1,1,1,1,1]⟩],[⟨2, ![0,0,0,0,0]⟩, ⟨6, ![0,1,0,0,0]⟩],[⟨3, ![0,0,2,0,1]⟩],[⟨1, ![0,0,1,0,2]⟩],[⟨2, ![0,0,1,1,1]⟩],[⟨12, ![2,1,0,2,0]⟩]], [], 0, ![3,2,2,2,2], 32⟩

private theorem donorChecked12 : check (FiveSectionData.axes 70) donorGenerators12 donorCertificate12 = true := by
  decide +kernel

private theorem divisor12_pos : PositiveOnBudget (FiveSectionData.axes 70) divisor12 :=
  section_pos (FiveSectionData.axes 70) donorGenerators12 donorCertificate12 donorChecked12
    ⟨⟨⟨True.intro, True.intro⟩, cff_proof (FiveSectionData.axes 70) false 3 ![0,4,2] (by decide +kernel)⟩, ⟨True.intro, cff_proof (FiveSectionData.axes 70) false 0 ![0,3,4] (by decide +kernel)⟩, ⟨True.intro, cff_proof (FiveSectionData.axes 70) false 1 ![0,3,2] (by decide +kernel)⟩, ⟨⟨True.intro, cff_proof (FiveSectionData.axes 70) false 1 ![0,3,2] (by decide +kernel)⟩, cff_proof (FiveSectionData.axes 70) false 3 ![0,4,2] (by decide +kernel)⟩, ⟨True.intro, cff_proof (FiveSectionData.axes 70) false 3 ![0,4,2] (by decide +kernel)⟩, ⟨⟨True.intro, cff_proof (FiveSectionData.axes 70) false 3 ![0,4,2] (by decide +kernel)⟩, cff_proof (FiveSectionData.axes 70) false 3 ![0,4,2] (by decide +kernel)⟩, ⟨True.intro, cff_proof (FiveSectionData.axes 70) true 0 ![0,3,4] (by decide +kernel)⟩, ⟨True.intro, cff_proof (FiveSectionData.axes 70) true 1 ![0,3,2] (by decide +kernel)⟩, ⟨True.intro, cff_proof (FiveSectionData.axes 70) true 3 ![0,4,2] (by decide +kernel)⟩, True.intro⟩

def divisor13 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 1]⟩,
    ⟨1, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 1, 1]⟩,
    ⟨1, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 1, 0]⟩,
    ⟨2, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 1, 0]⟩,
    ⟨1, ![1, 0, 0, 1, 1]⟩,
    ⟨2, ![1, 0, 1, 0, 0]⟩,
    ⟨1, ![1, 0, 1, 0, 1]⟩,
    ⟨1, ![1, 0, 1, 1, 0]⟩,
    ⟨1, ![1, 0, 1, 1, 1]⟩,
    ⟨2, ![1, 1, 0, 0, 0]⟩,
    ⟨-1, ![1, 1, 0, 0, 1]⟩,
    ⟨1, ![1, 1, 0, 1, 0]⟩,
    ⟨-1, ![1, 1, 0, 1, 1]⟩,
    ⟨2, ![1, 1, 1, 0, 0]⟩,
    ⟨1, ![1, 1, 1, 1, 0]⟩,
    ⟨1, ![2, 0, 0, 0, 0]⟩,
    ⟨1, ![2, 0, 0, 1, 1]⟩,
    ⟨1, ![2, 0, 1, 0, 0]⟩,
    ⟨1, ![2, 1, 0, 0, 0]⟩,
    ⟨-1, ![2, 1, 0, 0, 1]⟩,
    ⟨1, ![2, 1, 1, 0, 0]⟩]

private def donorGenerators13 : Fin 2 → Spec 5 :=
  ![.ccf 0 ![4,0,1],cffSpec false ![0,4,3]]

private def donorCertificate13 : Certificate 5 2 :=
  ⟨divisor13, [⟨1, ![0,0,0,0,0]⟩],
   ![[⟨1, ![0,0,0,0,0]⟩, ⟨1, ![0,0,0,1,0]⟩, ⟨1, ![1,0,0,0,0]⟩],[⟨1, ![0,0,1,0,0]⟩]], [], 0, ![2,1,1,1,1], 32⟩

private theorem donorChecked13 : check (FiveSectionData.axes 65) donorGenerators13 donorCertificate13 = true := by
  decide +kernel

private theorem divisor13_pos : PositiveOnBudget (FiveSectionData.axes 65) divisor13 :=
  section_pos (FiveSectionData.axes 65) donorGenerators13 donorCertificate13 donorChecked13
    ⟨cff_proof (FiveSectionData.axes 65) false 1 ![0,4,3] (by decide +kernel), True.intro⟩

def divisor14 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 1]⟩,
    ⟨2, ![0, 0, 1, 0, 0]⟩,
    ⟨2, ![0, 0, 1, 0, 1]⟩,
    ⟨1, ![0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 0, 1, 1, 1]⟩,
    ⟨1, ![0, 0, 2, 0, 0]⟩,
    ⟨1, ![0, 0, 2, 0, 1]⟩,
    ⟨2, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 1]⟩,
    ⟨1, ![0, 1, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 1, 1]⟩,
    ⟨4, ![0, 1, 1, 0, 0]⟩,
    ⟨2, ![0, 1, 1, 0, 1]⟩,
    ⟨2, ![0, 1, 2, 0, 0]⟩,
    ⟨1, ![0, 1, 2, 0, 1]⟩,
    ⟨-1, ![0, 1, 2, 1, 0]⟩,
    ⟨-1, ![0, 1, 2, 1, 1]⟩,
    ⟨1, ![0, 2, 0, 0, 0]⟩,
    ⟨1, ![0, 2, 0, 1, 1]⟩,
    ⟨2, ![0, 2, 1, 0, 0]⟩,
    ⟨-1, ![0, 2, 1, 1, 0]⟩,
    ⟨1, ![0, 2, 1, 1, 1]⟩,
    ⟨1, ![0, 2, 2, 0, 0]⟩,
    ⟨-1, ![0, 2, 2, 1, 0]⟩,
    ⟨2, ![1, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 1]⟩,
    ⟨2, ![1, 0, 0, 1, 0]⟩,
    ⟨1, ![1, 0, 0, 1, 1]⟩,
    ⟨4, ![1, 0, 1, 0, 0]⟩,
    ⟨2, ![1, 0, 1, 0, 1]⟩,
    ⟨2, ![1, 0, 1, 1, 0]⟩,
    ⟨1, ![1, 0, 1, 1, 1]⟩,
    ⟨2, ![1, 0, 2, 0, 0]⟩,
    ⟨1, ![1, 0, 2, 0, 1]⟩,
    ⟨4, ![1, 1, 0, 0, 0]⟩,
    ⟨2, ![1, 1, 0, 1, 0]⟩,
    ⟨8, ![1, 1, 1, 0, 0]⟩,
    ⟨1, ![1, 1, 1, 0, 1]⟩,
    ⟨1, ![1, 1, 1, 1, 0]⟩,
    ⟨4, ![1, 1, 2, 0, 0]⟩,
    ⟨1, ![1, 1, 2, 0, 1]⟩,
    ⟨-1, ![1, 1, 2, 1, 0]⟩,
    ⟨2, ![1, 2, 0, 0, 0]⟩,
    ⟨-1, ![1, 2, 0, 0, 1]⟩,
    ⟨1, ![1, 2, 0, 1, 1]⟩,
    ⟨4, ![1, 2, 1, 0, 0]⟩,
    ⟨-1, ![1, 2, 1, 0, 1]⟩,
    ⟨-1, ![1, 2, 1, 1, 0]⟩,
    ⟨1, ![1, 2, 1, 1, 1]⟩,
    ⟨2, ![1, 2, 2, 0, 0]⟩,
    ⟨-1, ![1, 2, 2, 1, 0]⟩,
    ⟨1, ![2, 0, 0, 0, 0]⟩,
    ⟨1, ![2, 0, 0, 1, 0]⟩,
    ⟨2, ![2, 0, 1, 0, 0]⟩,
    ⟨1, ![2, 0, 1, 1, 0]⟩,
    ⟨1, ![2, 0, 2, 0, 0]⟩,
    ⟨2, ![2, 1, 0, 0, 0]⟩,
    ⟨-1, ![2, 1, 0, 0, 1]⟩,
    ⟨1, ![2, 1, 0, 1, 0]⟩,
    ⟨-1, ![2, 1, 0, 1, 1]⟩,
    ⟨4, ![2, 1, 1, 0, 0]⟩,
    ⟨-1, ![2, 1, 1, 0, 1]⟩,
    ⟨1, ![2, 1, 1, 1, 0]⟩,
    ⟨2, ![2, 1, 2, 0, 0]⟩,
    ⟨1, ![2, 2, 0, 0, 0]⟩,
    ⟨-1, ![2, 2, 0, 0, 1]⟩,
    ⟨2, ![2, 2, 1, 0, 0]⟩,
    ⟨-1, ![2, 2, 1, 0, 1]⟩,
    ⟨1, ![2, 2, 2, 0, 0]⟩]

private def donorGenerators14 : Fin 5 → Spec 5 :=
  ![.ccf 0 ![4,0,1],.product (.ccf 0 ![4,0,1]) (.ccf 8 ![3,1,2]),.ccf 8 ![3,1,2],cffSpec false ![1,4,3],cffSpec true ![1,4,3]]

private def donorCertificate14 : Certificate 5 5 :=
  ⟨divisor14, [⟨3, ![0,0,0,0,0]⟩, ⟨3, ![0,1,0,0,0]⟩],
   ![[⟨4, ![1,1,1,0,0]⟩, ⟨3, ![1,1,1,1,0]⟩, ⟨2, ![1,2,1,0,0]⟩, ⟨3, ![1,2,1,1,0]⟩],[⟨3, ![0,0,0,0,0]⟩, ⟨3, ![0,0,1,0,0]⟩, ⟨3, ![0,1,0,0,0]⟩, ⟨3, ![0,1,1,0,0]⟩, ⟨3, ![1,0,0,0,0]⟩, ⟨3, ![1,1,0,0,0]⟩],[⟨1, ![1,0,1,0,0]⟩, ⟨1, ![1,0,1,0,1]⟩, ⟨2, ![1,1,1,0,0]⟩, ⟨2, ![1,1,1,0,1]⟩, ⟨1, ![1,2,1,0,0]⟩, ⟨3, ![1,2,1,0,1]⟩],[⟨1, ![1,1,2,0,0]⟩],[⟨2, ![1,0,1,0,0]⟩]], [], 0, ![2,3,2,1,1], 32⟩

private theorem donorChecked14 : check (FiveSectionData.axes 67) donorGenerators14 donorCertificate14 = true := by
  decide +kernel

private theorem divisor14_pos : PositiveOnBudget (FiveSectionData.axes 67) divisor14 :=
  section_pos (FiveSectionData.axes 67) donorGenerators14 donorCertificate14 donorChecked14
    ⟨⟨True.intro, True.intro⟩, cff_proof (FiveSectionData.axes 67) false 6 ![1,4,3] (by decide +kernel), cff_proof (FiveSectionData.axes 67) true 6 ![1,4,3] (by decide +kernel), True.intro⟩

def divisor199 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 1]⟩,
    ⟨1, ![0, 0, 1, 1, 0]⟩,
    ⟨2, ![0, 1, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 1]⟩,
    ⟨1, ![0, 1, 0, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 1, 1]⟩,
    ⟨2, ![0, 1, 1, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0, 1]⟩,
    ⟨1, ![0, 1, 1, 1, 0]⟩,
    ⟨1, ![0, 2, 0, 0, 0]⟩,
    ⟨1, ![0, 2, 0, 1, 1]⟩,
    ⟨1, ![0, 2, 1, 0, 0]⟩,
    ⟨1, ![0, 2, 1, 1, 1]⟩,
    ⟨2, ![1, 0, 0, 0, 0]⟩,
    ⟨2, ![1, 0, 0, 0, 1]⟩,
    ⟨1, ![1, 0, 0, 1, 0]⟩,
    ⟨1, ![1, 0, 0, 1, 1]⟩,
    ⟨1, ![1, 0, 1, 0, 0]⟩,
    ⟨1, ![1, 0, 1, 0, 1]⟩,
    ⟨1, ![1, 0, 1, 1, 0]⟩,
    ⟨4, ![1, 1, 0, 0, 0]⟩,
    ⟨2, ![1, 1, 0, 0, 1]⟩,
    ⟨2, ![1, 1, 1, 0, 0]⟩,
    ⟨1, ![1, 1, 1, 0, 1]⟩,
    ⟨-2, ![1, 1, 1, 1, 1]⟩,
    ⟨2, ![1, 2, 0, 0, 0]⟩,
    ⟨-1, ![1, 2, 0, 1, 0]⟩,
    ⟨1, ![1, 2, 0, 1, 1]⟩,
    ⟨1, ![1, 2, 1, 0, 0]⟩,
    ⟨-1, ![1, 2, 1, 1, 0]⟩,
    ⟨1, ![2, 0, 0, 0, 0]⟩,
    ⟨1, ![2, 0, 0, 0, 1]⟩,
    ⟨1, ![2, 0, 1, 1, 0]⟩,
    ⟨1, ![2, 0, 1, 1, 1]⟩,
    ⟨2, ![2, 1, 0, 0, 0]⟩,
    ⟨1, ![2, 1, 0, 0, 1]⟩,
    ⟨-1, ![2, 1, 0, 1, 0]⟩,
    ⟨-1, ![2, 1, 0, 1, 1]⟩,
    ⟨1, ![2, 1, 1, 1, 0]⟩,
    ⟨1, ![2, 2, 0, 0, 0]⟩,
    ⟨-1, ![2, 2, 0, 1, 0]⟩]

private def donorGenerators199 : Fin 2 → Spec 5 :=
  ![.ccf 0 ![3,0,1],.square 0 1 1 1]

private def donorCertificate199 : Certificate 5 2 :=
  ⟨divisor199, [⟨1, ![0,0,0,0,0]⟩],
   ![[⟨1, ![0,0,0,0,0]⟩, ⟨1, ![0,1,0,0,0]⟩, ⟨1, ![0,1,1,0,0]⟩, ⟨1, ![1,0,0,0,0]⟩, ⟨1, ![1,0,0,0,1]⟩, ⟨1, ![1,1,0,0,0]⟩],[⟨1, ![0,0,1,1,1]⟩]], [], 0, ![2,2,1,1,1], 32⟩

private theorem donorChecked199 : check (FiveSectionData.axes 71) donorGenerators199 donorCertificate199 = true := by
  decide +kernel

private theorem divisor199_pos : PositiveOnBudget (FiveSectionData.axes 71) divisor199 :=
  section_pos (FiveSectionData.axes 71) donorGenerators199 donorCertificate199 donorChecked199
    True.intro

private def donor0 : Donor 4 := ⟨FourSectionData.axes 36, divisor5⟩

private def donor3 : Donor 3 := ⟨TripleSectionData.axes 15, divisor3⟩

private def donor4 : Donor 4 := ⟨FourSectionData.axes 37, divisor11⟩

private def donor5 : Donor 5 := ⟨FiveSectionData.axes 70, divisor12⟩

private def donor6 : Donor 5 := ⟨FiveSectionData.axes 65, divisor13⟩

private def donor7 : Donor 5 := ⟨FiveSectionData.axes 67, divisor14⟩

private def generator55 : Spec 6 := .lift 0 ![0, 1, 4] donor3

private def generator62 : Spec 6 := .lift 12 ![2, 0, 1, 4] donor0

private def generator101 : Spec 6 := .lift 6 ![1, 0, 2, 5] donor0

private def generator106 : Spec 6 := .lift 2 ![0, 2, 5] donor3

private def generator119 : Spec 6 := .lift 6 ![1, 0, 2, 5, 4] donor7

private def generators93 : Fin 19 → Spec 6 := ![generator55,
    .lift 0 ![0, 1, 3, 4] donor4,
    .lift 1 ![0, 1, 5, 4] donor4,
    generator106,
    .lift 2 ![0, 2, 3, 5] donor4,
    .lift 3 ![0, 2, 4, 5] donor4,
    .lift 0 ![0, 1, 3, 4, 5] donor5,
    .lift 2 ![0, 2, 3, 5, 4] donor5,
    .product (generator55) (generator55),
    .product (generator55) (generator101),
    .product (generator106) (generator106),
    .product (generator106) (generator62),
    .product (generator62) (generator62),
    .product (generator62) (generator101),
    .product (generator62) (.lift 2 ![0, 2, 1, 3, 5] donor6),
    .product (generator62) (generator119),
    .product (generator101) (generator101),
    .product (generator101) (.lift 0 ![0, 1, 2, 3, 4] donor6),
    .product (generator101) (generator119)]

private def certificate93 : Certificate 6 19 :=
  ⟨terms 93,
   constTable 6,
   ![[⟨2, ![0, 1, 0, 0, 1, 1]⟩,
    ⟨2, ![0, 1, 0, 0, 1, 2]⟩,
    ⟨3, ![0, 1, 0, 1, 0, 1]⟩,
    ⟨3, ![0, 1, 0, 1, 1, 1]⟩,
    ⟨2, ![0, 1, 0, 1, 1, 2]⟩,
    ⟨1, ![0, 1, 0, 2, 0, 0]⟩,
    ⟨4, ![0, 1, 0, 2, 1, 0]⟩,
    ⟨8, ![0, 1, 0, 2, 1, 1]⟩,
    ⟨4, ![0, 1, 0, 2, 1, 2]⟩,
    ⟨4, ![0, 1, 1, 1, 1, 1]⟩,
    ⟨7, ![0, 1, 1, 2, 1, 0]⟩,
    ⟨12, ![0, 1, 1, 2, 1, 1]⟩,
    ⟨3, ![0, 2, 0, 1, 0, 1]⟩,
    ⟨2, ![0, 2, 0, 1, 0, 2]⟩,
    ⟨4, ![0, 2, 0, 2, 0, 0]⟩,
    ⟨8, ![0, 2, 0, 2, 0, 1]⟩,
    ⟨4, ![0, 2, 0, 2, 0, 2]⟩,
    ⟨12, ![0, 2, 1, 2, 0, 0]⟩,
    ⟨11, ![0, 2, 1, 2, 0, 1]⟩,
    ⟨6, ![0, 2, 2, 2, 0, 0]⟩,
    ⟨3, ![1, 0, 1, 1, 1, 2]⟩,
    ⟨3, ![1, 2, 0, 1, 1, 0]⟩,
    ⟨2, ![1, 2, 0, 1, 1, 1]⟩,
    ⟨2, ![2, 1, 1, 0, 0, 0]⟩,
    ⟨2, ![2, 1, 2, 0, 0, 1]⟩],
   [⟨2, ![0, 0, 0, 1, 1, 0]⟩,
    ⟨5, ![0, 1, 0, 1, 0, 0]⟩,
    ⟨4, ![0, 1, 0, 1, 0, 1]⟩,
    ⟨2, ![0, 1, 1, 0, 1, 0]⟩,
    ⟨4, ![0, 1, 1, 0, 1, 1]⟩,
    ⟨5, ![0, 1, 1, 1, 1, 0]⟩,
    ⟨6, ![0, 1, 2, 1, 1, 0]⟩,
    ⟨1, ![0, 2, 1, 1, 0, 1]⟩],
   [⟨1, ![0, 2, 1, 1, 0, 0]⟩],
   [⟨2, ![0, 0, 1, 0, 1, 1]⟩,
    ⟨2, ![0, 0, 1, 0, 2, 1]⟩,
    ⟨3, ![0, 0, 1, 1, 1, 0]⟩,
    ⟨3, ![0, 0, 1, 1, 1, 1]⟩,
    ⟨2, ![0, 0, 1, 1, 2, 1]⟩,
    ⟨1, ![0, 0, 1, 2, 0, 0]⟩,
    ⟨4, ![0, 0, 1, 2, 0, 1]⟩,
    ⟨8, ![0, 0, 1, 2, 1, 1]⟩,
    ⟨4, ![0, 0, 1, 2, 2, 1]⟩,
    ⟨3, ![0, 0, 2, 1, 1, 0]⟩,
    ⟨2, ![0, 0, 2, 1, 2, 0]⟩,
    ⟨4, ![0, 0, 2, 2, 0, 0]⟩,
    ⟨8, ![0, 0, 2, 2, 1, 0]⟩,
    ⟨4, ![0, 0, 2, 2, 2, 0]⟩,
    ⟨4, ![0, 1, 1, 1, 1, 1]⟩,
    ⟨7, ![0, 1, 1, 2, 0, 1]⟩,
    ⟨12, ![0, 1, 1, 2, 1, 1]⟩,
    ⟨12, ![0, 1, 2, 2, 0, 0]⟩,
    ⟨11, ![0, 1, 2, 2, 1, 0]⟩,
    ⟨6, ![0, 2, 2, 2, 0, 0]⟩,
    ⟨3, ![1, 0, 2, 1, 0, 1]⟩,
    ⟨2, ![1, 0, 2, 1, 1, 1]⟩,
    ⟨3, ![1, 1, 0, 1, 2, 1]⟩,
    ⟨2, ![2, 1, 1, 0, 0, 0]⟩,
    ⟨2, ![2, 2, 1, 0, 1, 0]⟩],
   [⟨2, ![0, 0, 0, 1, 0, 1]⟩,
    ⟨5, ![0, 0, 1, 1, 0, 0]⟩,
    ⟨4, ![0, 0, 1, 1, 1, 0]⟩,
    ⟨2, ![0, 1, 1, 0, 0, 1]⟩,
    ⟨4, ![0, 1, 1, 0, 1, 1]⟩,
    ⟨5, ![0, 1, 1, 1, 0, 1]⟩,
    ⟨1, ![0, 1, 2, 1, 1, 0]⟩,
    ⟨6, ![0, 2, 1, 1, 0, 1]⟩],
   [⟨1, ![0, 1, 2, 1, 0, 0]⟩],
   [⟨2, ![0, 1, 0, 0, 0, 0]⟩],
   [⟨2, ![0, 0, 1, 0, 0, 0]⟩],
   [⟨1, ![0, 0, 0, 1, 0, 0]⟩],
   [⟨2, ![0, 0, 0, 0, 0, 1]⟩,
    ⟨2, ![0, 0, 0, 0, 1, 0]⟩,
    ⟨5, ![0, 0, 0, 1, 1, 0]⟩,
    ⟨5, ![0, 1, 0, 1, 0, 0]⟩,
    ⟨2, ![1, 1, 0, 0, 1, 0]⟩],
   [⟨1, ![0, 0, 0, 1, 0, 0]⟩],
   [⟨2, ![0, 0, 0, 0, 0, 1]⟩,
    ⟨2, ![0, 0, 0, 0, 1, 0]⟩,
    ⟨5, ![0, 0, 0, 1, 0, 1]⟩,
    ⟨5, ![0, 0, 1, 1, 0, 0]⟩,
    ⟨2, ![1, 0, 1, 0, 0, 1]⟩],
   [⟨3, ![0, 1, 0, 1, 0, 0]⟩,
    ⟨2, ![0, 1, 0, 1, 0, 1]⟩],
   [⟨2, ![0, 0, 0, 0, 1, 1]⟩,
    ⟨6, ![0, 0, 0, 1, 1, 1]⟩,
    ⟨2, ![0, 0, 1, 0, 1, 0]⟩,
    ⟨6, ![0, 0, 1, 1, 1, 0]⟩,
    ⟨2, ![0, 1, 0, 0, 0, 1]⟩,
    ⟨6, ![0, 1, 0, 1, 0, 1]⟩,
    ⟨10, ![0, 1, 1, 1, 0, 0]⟩],
   [⟨2, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 1, 0, 0, 0]⟩],
   [⟨2, ![0, 0, 0, 0, 0, 0]⟩],
   [⟨3, ![0, 0, 1, 1, 0, 0]⟩,
    ⟨2, ![0, 0, 1, 1, 1, 0]⟩],
   [⟨1, ![0, 1, 1, 0, 0, 0]⟩],
   [⟨2, ![0, 0, 0, 0, 0, 0]⟩]],
   [],
   0, ![3, 3, 3, 2, 2, 2], 16⟩

private theorem checked93 : check (axes 93) generators93 certificate93 = true := by
  decide +kernel

theorem row93_pos : PositiveOnBudget (axes 93) (terms 93) :=
  section_pos (axes 93) generators93 certificate93 checked93 ⟨divisor3_pos, divisor11_pos, divisor11_pos, divisor3_pos, divisor11_pos, divisor11_pos, divisor12_pos, divisor12_pos, ⟨divisor3_pos, divisor3_pos⟩, ⟨divisor3_pos, divisor5_pos⟩, ⟨divisor3_pos, divisor3_pos⟩, ⟨divisor3_pos, divisor5_pos⟩, ⟨divisor5_pos, divisor5_pos⟩, ⟨divisor5_pos, divisor5_pos⟩, ⟨divisor5_pos, divisor13_pos⟩, ⟨divisor5_pos, divisor14_pos⟩, ⟨divisor5_pos, divisor5_pos⟩, ⟨divisor5_pos, divisor13_pos⟩, ⟨divisor5_pos, divisor14_pos⟩, True.intro⟩

private def donor8 : Donor 5 := ⟨FiveSectionData.axes 71, divisor199⟩

private def generators94 : Fin 1 → Spec 6 := ![.lift 0 ![0, 1, 3, 4, 5] donor8]

private def certificate94 : Certificate 6 1 :=
  ⟨terms 94,
   constTable 1,
   ![[⟨1, ![0, 0, 0, 0, 0, 0]⟩]],
   [[⟨1, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0, 0]⟩], [⟨1, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 1, 0, 0, 0]⟩], [⟨1, ![0, 0, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 0, 1, 0]⟩,
    ⟨1, ![0, 0, 0, 0, 1, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 0, 0]⟩,
    ⟨1, ![0, 0, 0, 1, 0, 1]⟩,
    ⟨1, ![0, 0, 0, 1, 1, 0]⟩,
    ⟨1, ![0, 1, 0, 0, 0, 0]⟩,
    ⟨1, ![0, 1, 0, 1, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 0, 0]⟩,
    ⟨1, ![1, 0, 0, 0, 0, 1]⟩,
    ⟨1, ![1, 1, 0, 0, 0, 0]⟩]],
   0, ![3, 3, 3, 2, 2, 2], 13⟩

private theorem checked94 : check (axes 94) generators94 certificate94 = true := by
  decide +kernel

theorem row94_pos : PositiveOnBudget (axes 94) (terms 94) :=
  section_pos (axes 94) generators94 certificate94 checked94 ⟨divisor199_pos, True.intro⟩

private theorem bounds93 : boundsCheck 93 = true := by decide +kernel

private theorem comparisons93 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 93) (terms 93) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity93 :
    GaleNumeratorBudget.SectionIdentity (axes 93) (fun x => SectionPolynomial.value x (terms 93)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 93 bounds93 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparisons93

/-- The closed-support budget on section 93. -/
theorem closed93 : PrincipalPairClosed.RawClosed {3,4,5,7,9,11} := by
  apply PrincipalPairClosed.rawClosed_of_budget
  intro S h
  have eq : (Finset.univ.map (axes 93)) = ({3,4,5,7,9,11} : Finset (Fin 13)) := by decide +kernel
  exact GaleNumeratorBudget.budgetOn_of_positive_terms (axes 93) (eq.symm ▸ h)
    (terms 93) identity93 row93_pos

private theorem bounds94 : boundsCheck 94 = true := by decide +kernel

private theorem comparisons94 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 94) (terms 94) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity94 :
    GaleNumeratorBudget.SectionIdentity (axes 94) (fun x => SectionPolynomial.value x (terms 94)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 94 bounds94 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparisons94

/-- The closed-support budget on section 94. -/
theorem closed94 : PrincipalPairClosed.RawClosed {3,4,5,7,9,12} := by
  apply PrincipalPairClosed.rawClosed_of_budget
  intro S h
  have eq : (Finset.univ.map (axes 94)) = ({3,4,5,7,9,12} : Finset (Fin 13)) := by decide +kernel
  exact GaleNumeratorBudget.budgetOn_of_positive_terms (axes 94) (eq.symm ▸ h)
    (terms 94) identity94 row94_pos

end OMA.MDO4.ManySingletonClosed
