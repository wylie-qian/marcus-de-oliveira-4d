import MDO4.CompactMixedCapLowCore
import MDO4.CompactMixedCapGenerators

/-! Integer multipliers for the four low-cap coefficient checks. -/
namespace OMA.MDO4.CompactMixedCapLowData

open SectionPolynomial (Term value)
open SectionExpression (Expr)
open CompactMixedCapLowCore (Certificate slice numerator residual)
open CompactMixedCapGenerators (low)

def original (r : Fin 2) : List (Term 5) := slice (r.val+1) (SixSectionData.terms 22)

private def D (r : Fin 2) : ℕ := if r=0 then 6 else 5
private def p (r : Fin 2) := numerator (D r) (original r)

set_option maxRecDepth 28000
set_option maxHeartbeats 0

private def c (r : Fin 2) (upper : Bool) : Certificate 19 :=
  if r = 0 then
    if upper then ⟨2, 4, [(0, [2304, 4176, 2072, 8277, 2077]),
      (1, [2053, 3093, 2058, 2074]),
      (2, [11328, 4416, 4224, 4240, 5189, 4421, 8325, 1173, 1158]),
      (3, [1046, 1110, 1051]),
      (4, [2384, 2370]),
      (5, [1024, 4101, 3082, 1039]),
      (6, [1098]),
      (8, [4234]),
      (9, [2320, 4421, 4426]),
      (10, [2080, 4192, 2208, 4133, 4197, 2090]),
      (11, [1296, 1477, 1306]),
      (12, [3461, 2581]),
      (14, [1424]),
      (16, [1040, 1296]),
      (18, [1376, 1554, 1559])]⟩
    else ⟨1, 3, [(7, [339]),
      (10, [333, 414, 261, 585, 423, 531, 1098, 693, 315, 639, 477, 508, 1075, 670, 535, 1102, 697, 269, 593, 431])]⟩
  else
    if upper then ⟨4, 3, [(1, [976, 494]),
      (2, [1971, 1080, 1026, 1056]),
      (3, [250]),
      (7, [573]),
      (8, [1084]),
      (9, [1030]),
      (10, [1134, 1953, 1305, 3438, 1089, 1035, 895, 2929, 1066, 1984, 989]),
      (11, [1053, 648, 571, 332]),
      (13, [516]),
      (14, [327]),
      (15, [1012]),
      (16, [810]),
      (17, [495]),
      (18, [981, 576, 1089, 580, 623])]⟩
    else ⟨1, 3, [(7, [573]),
      (10, [324, 648, 432, 252, 819, 657, 522, 1332, 927, 306, 630, 468, 499, 1309, 904, 526, 1093, 688, 260, 584, 422])]⟩

private def box : Fin 5 → ℕ := ![7,6,3,3,2]
private theorem checked (r : Fin 2) (upper : Bool) : SectionExpression.checkNonnegativeAt
    box 18 (residual upper 4 low (p r) (c r upper)) = true := by
  fin_cases r <;> cases upper <;> decide +kernel

private def donor (r : Fin 2) (_ : Fin 1) : Expr 5 := .table (p r)
private def one : List (Term 5 × Fin 1) := [(⟨1,fun _ => 0⟩,0)]

private theorem compressed (r : Fin 2) :
    PrincipalNumerator.check 7 (D r) 1 (original r) [] (donor r) one = true := by
  fin_cases r <;> decide +kernel

theorem nonneg (r : Fin 2) (x z : Fin 5 → ℝ) (u : ℝ)
    (h : PrincipalNumerator.Coordinates x z u) (hz : ∀ j, 0 ≤ z j)
    (hg : ∀ j, 0 ≤ value z (low j)) : 0 ≤ value x (original r) := by
  have hm (upper : Bool) : 0 < (c r upper).scale := by
    fin_cases r <;> cases upper <;> decide
  have hp := CompactMixedCapLowCore.nonneg 4 low (p r) (c r) (fun _ => box) (fun _ => 18)
    hm (checked r) z hz hg
  exact PrincipalNumerator.nonneg_of_check 7 (D r) 1 _ _ _ _ (compressed r) x z u h hz (fun _ => hp)

end OMA.MDO4.CompactMixedCapLowData
