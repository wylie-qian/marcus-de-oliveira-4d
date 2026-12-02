import MDO4.CompactSectionRowsValues
import MDO4.CompactSectionRecovery
import MDO4.ContactRectangleRows

/-! Exact squares for the 88 six-axis sections without a contact rectangle. -/
namespace OMA.MDO4.CompactSectionRows

open CompactSectionRecovery (box point FactorFits Sample square_of_samples)
open CompactSectionMixedBases (place)
open CompactSectionRowsValues
open SixSectionData (axes terms)
open MvPolynomial SpectralCoefficientBound SpectralEliminant SectionPolynomial

/-- The rows certified numerically are precisely the complement of the rectangle rows. -/
def checkedRows : Finset (Fin 103) := Finset.univ \ ContactRectangleRows.cases

theorem checkedRows_card : checkedRows.card = 88 := by decide +kernel

private theorem sample_of_checked (j : Fin 103) (b : Fin 7) (a : Fin 6 → Fin 13)
    (p : Fin 6 → ℕ) (w : ℕ)
    (ha : a = axes j) (hp : p = place (box j))
    (hl : a (Fin.last 5) = CompactSectionRowsBasis.axis b)
    (h : Checked b a p w (terms j)) : Sample j ((2:ℤ)^w) := by
  have hh := eliminant_of_checked b a p w (terms j) hl h
  change eliminant (TripleKroneckerValue.gap a (fun i => (2:ℤ)^(w*p i))) =
      -(432:ℤ)*(value (fun i => (2:ℤ)^(w*p i)) (terms j))^2 at hh
  have hpoint : (fun i => (2:ℤ)^(w*p i)) = point j ((2:ℤ)^w) := by
    funext i
    simp only [point,hp,pow_mul]
  rw [ha,hpoint] at hh
  unfold Sample
  rw [CompactSectionRecovery.eval_section_gap]
  exact hh

private theorem square_of_pair (j : Fin 103) (b : Fin 7) (a : Fin 6 → Fin 13)
    (p : Fin 6 → ℕ) (hs : a = axes j ∧ p = place (box j) ∧
      a (Fin.last 5) = CompactSectionRowsBasis.axis b)
    (hf : FactorFits j) (h38 : Checked b a p 38 (terms j)) (h40 : Checked b a p 40 (terms j)) :
    eliminant (sectionGap (axes j)) =
      -(432 : MvPolynomial (Fin 6) ℤ)*(polynomial (terms j))^2 :=
  square_of_samples j hf (sample_of_checked j b a p 38 hs.1 hs.2.1 hs.2.2 h38)
    (sample_of_checked j b a p 40 hs.1 hs.2.1 hs.2.2 h40)

set_option maxRecDepth 96000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
/-- Every selected row has the eliminant square of its stated integral factor. -/
theorem square_of_mem (j : Fin 103) (hj : j ∈ checkedRows) :
    eliminant (sectionGap (axes j)) =
      -(432 : MvPolynomial (Fin 6) ℤ)*(polynomial (terms j))^2 := by
  fin_cases j
  · exact square_of_pair 0 0 ![5, 1, 2, 3, 4, 0] ![1, 7, 35, 175, 1225, 8575]
      (by decide +kernel) (by decide +kernel) row0_38 row0_40
  · exact square_of_pair 1 1 ![0, 1, 2, 3, 4, 7] ![1, 5, 25, 125, 875, 6125]
      (by decide +kernel) (by decide +kernel) row1_38 row1_40
  · exact square_of_pair 2 3 ![0, 1, 2, 3, 4, 9] ![1, 5, 25, 125, 875, 6125]
      (by decide +kernel) (by decide +kernel) row2_38 row2_40
  · exact square_of_pair 3 4 ![0, 1, 2, 3, 4, 10] ![1, 5, 25, 125, 875, 6125]
      (by decide +kernel) (by decide +kernel) row3_38 row3_40
  · exact square_of_pair 4 2 ![0, 1, 2, 3, 7, 8] ![1, 5, 25, 125, 875, 4375]
      (by decide +kernel) (by decide +kernel) row4_38 row4_40
  · exact square_of_pair 5 3 ![0, 1, 2, 3, 7, 9] ![1, 5, 25, 125, 875, 4375]
      (by decide +kernel) (by decide +kernel) row5_38 row5_40
  · exact square_of_pair 6 4 ![0, 1, 2, 3, 7, 10] ![1, 5, 25, 125, 875, 4375]
      (by decide +kernel) (by decide +kernel) row6_38 row6_40
  · exact square_of_pair 7 4 ![0, 1, 2, 3, 8, 10] ![1, 5, 25, 125, 875, 4375]
      (by decide +kernel) (by decide +kernel) row7_38 row7_40
  · exact square_of_pair 8 3 ![0, 1, 2, 7, 8, 9] ![1, 5, 25, 125, 625, 3125]
      (by decide +kernel) (by decide +kernel) row8_38 row8_40
  · exact square_of_pair 9 5 ![0, 1, 2, 7, 9, 11] ![1, 5, 25, 125, 625, 3125]
      (by decide +kernel) (by decide +kernel) row9_38 row9_40
  · exact square_of_pair 10 6 ![0, 1, 2, 7, 9, 12] ![1, 5, 25, 125, 625, 3125]
      (by decide +kernel) (by decide +kernel) row10_38 row10_40
  · exact square_of_pair 11 0 ![6, 1, 3, 4, 5, 0] ![1, 7, 35, 245, 1715, 12005]
      (by decide +kernel) (by decide +kernel) row11_38 row11_40
  · exact square_of_pair 12 1 ![0, 1, 3, 4, 5, 7] ![1, 5, 25, 175, 1225, 8575]
      (by decide +kernel) (by decide +kernel) row12_38 row12_40
  · exact square_of_pair 13 2 ![0, 1, 3, 4, 5, 8] ![1, 5, 25, 175, 1225, 8575]
      (by decide +kernel) (by decide +kernel) row13_38 row13_40
  · exact square_of_pair 14 3 ![0, 1, 3, 4, 5, 9] ![1, 5, 25, 175, 1225, 8575]
      (by decide +kernel) (by decide +kernel) row14_38 row14_40
  · exact square_of_pair 15 4 ![0, 1, 3, 4, 5, 10] ![1, 5, 25, 175, 1225, 8575]
      (by decide +kernel) (by decide +kernel) row15_38 row15_40
  · exact square_of_pair 16 2 ![0, 1, 3, 4, 7, 8] ![1, 5, 25, 175, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row16_38 row16_40
  · exact square_of_pair 17 3 ![0, 1, 3, 4, 7, 9] ![1, 5, 25, 175, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row17_38 row17_40
  · exact square_of_pair 18 4 ![0, 1, 3, 4, 7, 10] ![1, 5, 25, 175, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row18_38 row18_40
  · exact square_of_pair 19 5 ![0, 1, 3, 4, 7, 11] ![1, 5, 25, 175, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row19_38 row19_40
  · exact square_of_pair 20 6 ![0, 1, 3, 4, 7, 12] ![1, 5, 25, 175, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row20_38 row20_40
  · exact square_of_pair 21 4 ![0, 1, 3, 4, 9, 10] ![1, 5, 25, 175, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row21_38 row21_40
  · exact square_of_pair 22 5 ![0, 1, 3, 4, 9, 11] ![1, 5, 25, 175, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row22_38 row22_40
  · exact square_of_pair 23 5 ![0, 1, 3, 4, 10, 11] ![1, 5, 25, 175, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row23_38 row23_40
  · exact square_of_pair 24 6 ![0, 1, 3, 4, 11, 12] ![1, 5, 25, 175, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row24_38 row24_40
  · exact square_of_pair 25 2 ![0, 1, 3, 6, 7, 8] ![1, 5, 25, 175, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row25_38 row25_40
  · exact square_of_pair 26 3 ![0, 1, 3, 6, 7, 9] ![1, 5, 25, 175, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row26_38 row26_40
  · exact square_of_pair 27 3 ![0, 1, 3, 6, 8, 9] ![1, 5, 25, 175, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row27_38 row27_40
  · exact square_of_pair 28 4 ![0, 1, 3, 6, 9, 10] ![1, 5, 25, 175, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row28_38 row28_40
  · exact square_of_pair 29 5 ![0, 1, 3, 6, 9, 11] ![1, 5, 25, 175, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row29_38 row29_40
  · exact square_of_pair 30 6 ![0, 1, 3, 6, 9, 12] ![1, 5, 25, 175, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row30_38 row30_40
  · exact square_of_pair 31 3 ![0, 1, 3, 7, 8, 9] ![1, 5, 25, 175, 875, 4375]
      (by decide +kernel) (by decide +kernel) row31_38 row31_40
  · exact square_of_pair 32 4 ![0, 1, 3, 7, 8, 10] ![1, 5, 25, 175, 875, 4375]
      (by decide +kernel) (by decide +kernel) row32_38 row32_40
  · exact square_of_pair 33 4 ![0, 1, 3, 7, 9, 10] ![1, 5, 25, 175, 875, 4375]
      (by decide +kernel) (by decide +kernel) row33_38 row33_40
  · exact square_of_pair 34 5 ![0, 1, 3, 7, 9, 11] ![1, 5, 25, 175, 875, 4375]
      (by decide +kernel) (by decide +kernel) row34_38 row34_40
  · exact square_of_pair 35 6 ![0, 1, 3, 7, 9, 12] ![1, 5, 25, 175, 875, 4375]
      (by decide +kernel) (by decide +kernel) row35_38 row35_40
  · exact square_of_pair 36 6 ![0, 1, 3, 7, 10, 12] ![1, 5, 25, 175, 875, 4375]
      (by decide +kernel) (by decide +kernel) row36_38 row36_40
  · exact square_of_pair 37 4 ![0, 1, 3, 8, 9, 10] ![1, 5, 25, 175, 875, 4375]
      (by decide +kernel) (by decide +kernel) row37_38 row37_40
  · exact square_of_pair 38 5 ![0, 1, 3, 8, 9, 11] ![1, 5, 25, 175, 875, 4375]
      (by decide +kernel) (by decide +kernel) row38_38 row38_40
  · exact square_of_pair 39 6 ![0, 1, 3, 8, 9, 12] ![1, 5, 25, 175, 875, 4375]
      (by decide +kernel) (by decide +kernel) row39_38 row39_40
  · exact square_of_pair 40 6 ![0, 1, 3, 8, 10, 12] ![1, 5, 25, 175, 875, 4375]
      (by decide +kernel) (by decide +kernel) row40_38 row40_40
  · exact square_of_pair 41 5 ![0, 1, 3, 9, 10, 11] ![1, 5, 25, 175, 875, 4375]
      (by decide +kernel) (by decide +kernel) row41_38 row41_40
  · exact square_of_pair 42 6 ![0, 1, 3, 9, 10, 12] ![1, 5, 25, 175, 875, 4375]
      (by decide +kernel) (by decide +kernel) row42_38 row42_40
  · exact square_of_pair 43 4 ![0, 1, 7, 8, 9, 10] ![1, 5, 25, 125, 625, 3125]
      (by decide +kernel) (by decide +kernel) row43_38 row43_40
  · exact square_of_pair 44 5 ![0, 1, 7, 8, 9, 11] ![1, 5, 25, 125, 625, 3125]
      (by decide +kernel) (by decide +kernel) row44_38 row44_40
  · exact square_of_pair 45 5 ![0, 1, 7, 9, 10, 11] ![1, 5, 25, 125, 625, 3125]
      (by decide +kernel) (by decide +kernel) row45_38 row45_40
  · exact square_of_pair 46 6 ![0, 1, 9, 10, 11, 12] ![1, 5, 25, 125, 625, 3125]
      (by decide +kernel) (by decide +kernel) row46_38 row46_40
  · exact False.elim ((by decide +kernel : (47 : Fin 103) ∉ checkedRows) hj)
  · exact square_of_pair 48 3 ![0, 3, 4, 5, 6, 9] ![1, 5, 35, 245, 1715, 12005]
      (by decide +kernel) (by decide +kernel) row48_38 row48_40
  · exact False.elim ((by decide +kernel : (49 : Fin 103) ∉ checkedRows) hj)
  · exact square_of_pair 50 3 ![0, 3, 4, 5, 7, 9] ![1, 5, 35, 245, 1715, 8575]
      (by decide +kernel) (by decide +kernel) row50_38 row50_40
  · exact square_of_pair 51 4 ![0, 3, 4, 5, 7, 10] ![1, 5, 35, 245, 1715, 8575]
      (by decide +kernel) (by decide +kernel) row51_38 row51_40
  · exact False.elim ((by decide +kernel : (52 : Fin 103) ∉ checkedRows) hj)
  · exact False.elim ((by decide +kernel : (53 : Fin 103) ∉ checkedRows) hj)
  · exact square_of_pair 54 3 ![0, 3, 4, 5, 8, 9] ![1, 5, 35, 245, 1715, 8575]
      (by decide +kernel) (by decide +kernel) row54_38 row54_40
  · exact square_of_pair 55 4 ![0, 3, 4, 5, 8, 10] ![1, 5, 35, 245, 1715, 8575]
      (by decide +kernel) (by decide +kernel) row55_38 row55_40
  · exact False.elim ((by decide +kernel : (56 : Fin 103) ∉ checkedRows) hj)
  · exact square_of_pair 57 4 ![0, 3, 4, 5, 9, 10] ![1, 5, 35, 245, 1715, 8575]
      (by decide +kernel) (by decide +kernel) row57_38 row57_40
  · exact square_of_pair 58 3 ![0, 3, 4, 7, 8, 9] ![1, 5, 35, 245, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row58_38 row58_40
  · exact square_of_pair 59 4 ![0, 3, 4, 7, 8, 10] ![1, 5, 35, 245, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row59_38 row59_40
  · exact False.elim ((by decide +kernel : (60 : Fin 103) ∉ checkedRows) hj)
  · exact square_of_pair 61 4 ![0, 3, 4, 7, 9, 10] ![1, 5, 35, 245, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row61_38 row61_40
  · exact square_of_pair 62 5 ![0, 3, 4, 7, 9, 11] ![1, 5, 35, 245, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row62_38 row62_40
  · exact square_of_pair 63 6 ![0, 3, 4, 7, 9, 12] ![1, 5, 35, 245, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row63_38 row63_40
  · exact square_of_pair 64 5 ![0, 3, 4, 7, 10, 11] ![1, 5, 35, 245, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row64_38 row64_40
  · exact square_of_pair 65 6 ![0, 3, 4, 7, 10, 12] ![1, 5, 35, 245, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row65_38 row65_40
  · exact square_of_pair 66 3 ![0, 3, 5, 7, 8, 9] ![1, 5, 35, 245, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row66_38 row66_40
  · exact False.elim ((by decide +kernel : (67 : Fin 103) ∉ checkedRows) hj)
  · exact False.elim ((by decide +kernel : (68 : Fin 103) ∉ checkedRows) hj)
  · exact square_of_pair 69 4 ![0, 3, 5, 7, 9, 10] ![1, 5, 35, 245, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row69_38 row69_40
  · exact square_of_pair 70 5 ![0, 3, 5, 7, 9, 11] ![1, 5, 35, 245, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row70_38 row70_40
  · exact square_of_pair 71 6 ![0, 3, 5, 7, 9, 12] ![1, 5, 35, 245, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row71_38 row71_40
  · exact square_of_pair 72 5 ![0, 3, 5, 7, 10, 11] ![1, 5, 35, 245, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row72_38 row72_40
  · exact square_of_pair 73 6 ![0, 3, 5, 7, 10, 12] ![1, 5, 35, 245, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row73_38 row73_40
  · exact False.elim ((by decide +kernel : (74 : Fin 103) ∉ checkedRows) hj)
  · exact square_of_pair 75 5 ![0, 3, 5, 9, 10, 11] ![1, 5, 35, 245, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row75_38 row75_40
  · exact square_of_pair 76 6 ![0, 3, 5, 9, 10, 12] ![1, 5, 35, 245, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row76_38 row76_40
  · exact square_of_pair 77 6 ![0, 3, 5, 9, 11, 12] ![1, 5, 35, 245, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row77_38 row77_40
  · exact square_of_pair 78 4 ![0, 3, 7, 8, 9, 10] ![1, 5, 35, 175, 875, 4375]
      (by decide +kernel) (by decide +kernel) row78_38 row78_40
  · exact square_of_pair 79 5 ![0, 3, 7, 8, 9, 11] ![1, 5, 35, 175, 875, 4375]
      (by decide +kernel) (by decide +kernel) row79_38 row79_40
  · exact square_of_pair 80 6 ![0, 3, 7, 8, 9, 12] ![1, 5, 35, 175, 875, 4375]
      (by decide +kernel) (by decide +kernel) row80_38 row80_40
  · exact square_of_pair 81 5 ![0, 3, 7, 8, 10, 11] ![1, 5, 35, 175, 875, 4375]
      (by decide +kernel) (by decide +kernel) row81_38 row81_40
  · exact square_of_pair 82 6 ![0, 3, 7, 8, 10, 12] ![1, 5, 35, 175, 875, 4375]
      (by decide +kernel) (by decide +kernel) row82_38 row82_40
  · exact False.elim ((by decide +kernel : (83 : Fin 103) ∉ checkedRows) hj)
  · exact square_of_pair 84 5 ![0, 3, 7, 9, 10, 11] ![1, 5, 35, 175, 875, 4375]
      (by decide +kernel) (by decide +kernel) row84_38 row84_40
  · exact square_of_pair 85 6 ![0, 3, 7, 9, 10, 12] ![1, 5, 35, 175, 875, 4375]
      (by decide +kernel) (by decide +kernel) row85_38 row85_40
  · exact square_of_pair 86 6 ![0, 3, 8, 9, 10, 12] ![1, 5, 35, 175, 875, 4375]
      (by decide +kernel) (by decide +kernel) row86_38 row86_40
  · exact square_of_pair 87 5 ![0, 7, 8, 9, 10, 11] ![1, 5, 25, 125, 625, 3125]
      (by decide +kernel) (by decide +kernel) row87_38 row87_40
  · exact square_of_pair 88 6 ![0, 7, 8, 9, 11, 12] ![1, 5, 25, 125, 625, 3125]
      (by decide +kernel) (by decide +kernel) row88_38 row88_40
  · exact False.elim ((by decide +kernel : (89 : Fin 103) ∉ checkedRows) hj)
  · exact False.elim ((by decide +kernel : (90 : Fin 103) ∉ checkedRows) hj)
  · exact False.elim ((by decide +kernel : (91 : Fin 103) ∉ checkedRows) hj)
  · exact False.elim ((by decide +kernel : (92 : Fin 103) ∉ checkedRows) hj)
  · exact square_of_pair 93 5 ![3, 4, 5, 7, 9, 11] ![1, 7, 49, 343, 1715, 8575]
      (by decide +kernel) (by decide +kernel) row93_38 row93_40
  · exact square_of_pair 94 6 ![3, 4, 5, 7, 9, 12] ![1, 7, 49, 343, 1715, 8575]
      (by decide +kernel) (by decide +kernel) row94_38 row94_40
  · exact square_of_pair 95 6 ![3, 4, 5, 7, 10, 12] ![1, 7, 49, 343, 1715, 8575]
      (by decide +kernel) (by decide +kernel) row95_38 row95_40
  · exact square_of_pair 96 5 ![3, 4, 5, 8, 9, 11] ![1, 7, 49, 343, 1715, 8575]
      (by decide +kernel) (by decide +kernel) row96_38 row96_40
  · exact False.elim ((by decide +kernel : (97 : Fin 103) ∉ checkedRows) hj)
  · exact square_of_pair 98 5 ![3, 4, 7, 8, 9, 11] ![1, 7, 49, 245, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row98_38 row98_40
  · exact square_of_pair 99 5 ![3, 4, 7, 9, 10, 11] ![1, 7, 49, 245, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row99_38 row99_40
  · exact square_of_pair 100 6 ![3, 4, 7, 9, 10, 12] ![1, 7, 49, 245, 1225, 6125]
      (by decide +kernel) (by decide +kernel) row100_38 row100_40
  · exact square_of_pair 101 5 ![3, 7, 8, 9, 10, 11] ![1, 7, 35, 175, 875, 4375]
      (by decide +kernel) (by decide +kernel) row101_38 row101_40
  · exact square_of_pair 102 6 ![7, 8, 9, 10, 11, 12] ![1, 5, 25, 125, 625, 3125]
      (by decide +kernel) (by decide +kernel) row102_38 row102_40

/-- A nonrectangle row is among the sections with a checked square. -/
theorem square_of_not_rectangle (j : Fin 103) (hj : j ∉ ContactRectangleRows.cases) :
    eliminant (sectionGap (axes j)) =
      -(432 : MvPolynomial (Fin 6) ℤ)*(polynomial (terms j))^2 :=
  square_of_mem j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,hj⟩)

end OMA.MDO4.CompactSectionRows
