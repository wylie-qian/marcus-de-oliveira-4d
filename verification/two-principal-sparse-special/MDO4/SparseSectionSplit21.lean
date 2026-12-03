import MDO4.SparseSectionSplitCommon
import MDO4.SixTwoSingletonData
import MDO4.SixSectionData

/-! The exact sparse coefficients on section 21. -/
namespace OMA.MDO4.SparseSectionSplit21

open scoped BigOperators
open SectionPolynomial (Term value)

private def addresses : List ℕ := (0x104100134d00136d0000000073cf00ffff00fff300000001efae03e3be02efbe0000000030c30033cf0033ff0030c30c33cf0cf3cf0cf3c000f3cf3ff3f33cf3cf3f33ff0000000000000000000000000c30c30cf3cf0cffff0cffff3cf3c33fffcf3ff3ff0cffff : ℕ).bitIndices

private def digits (i : Fin 363) : ℕ := (0x2121420421242144225422651244226512417702424512442242451244222444215542444215507724155424424155142442211221111001111221111221122445544447744884455554488557744444444554444224411552244224444118822aa2266115522aa77bb6666224422666666445544446666446655cc77cc55666677cc44bbcc4477664455664477664455442244116622664411662211cc2255cc556622662255ccaacc447766445566447766445544 >>> (4*i.val))%16

private def indexed (ks : List ℕ) (i : Fin 363) : Term 6 :=
  let k := ks[i.val]!
  let c := digits i
  ⟨if c=0 then -4 else (c : ℤ)-3, ![k/288%3,k/96%3,k/24%4,k/6%4,k/2%3,k%2]⟩

noncomputable def packedValue (y : Fin 6 → ℝ) :=
  ∑ i : Fin 363, let k := addresses[i.val]!; let c := digits i
    (if c=0 then -4 else (c : ℤ)-3) • y 0^(k/288%3)*y 1^(k/96%3)*y 2^(k/24%4)*y 3^(k/6%4)*y 4^(k/2%3)*y 5^(k%2)

private theorem indexed_value (y : Fin 6 → ℝ) (i : Fin 363) :
    ((indexed addresses i).coefficient : ℝ)*(∏ a, y a^(indexed addresses i).powers a) =
      (let k := addresses[i.val]!; let c := digits i
        (if c=0 then -4 else (c : ℤ)-3) • y 0^(k/288%3)*y 1^(k/96%3)*y 2^(k/24%4)*y 3^(k/6%4)*y 4^(k/2%3)*y 5^(k%2)) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_five]
  simp only [indexed, zsmul_eq_mul]
  generalize addresses[i.val]! = k
  let c : ℝ := (if digits i = 0 then -4 else (digits i : ℤ)-3 : ℤ)
  change c*(y 0^(k/288%3)*(y 1^(k/96%3)*y 2^(k/24%4)*y 3^(k/6%4)*y 4^(k/2%3)*y 5^(k%2))) = _
  ring

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
private theorem decoded : List.ofFn (indexed addresses) = SixTwoSingletonData.stripped := by
  have h : addresses = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,18,19,24,25,26,27,28,29,30,31,32,33,36,37,38,39,40,41,42,43,44,45,48,49,50,51,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,72,73,78,79,80,81,84,85,86,87,90,91,92,93,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,114,115,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,138,139,144,145,146,147,150,151,152,153,156,157,158,159,162,163,168,169,174,175,180,181,186,187,288,289,290,291,292,293,294,295,296,297,300,301,304,305,306,307,308,309,312,313,314,315,318,319,320,321,324,325,326,327,330,331,332,333,336,337,340,341,342,343,344,345,348,349,350,351,352,353,354,355,356,357,360,361,362,363,366,367,368,369,372,373,374,375,390,391,392,393,396,397,398,399,402,403,408,409,410,411,414,415,416,417,420,421,422,423,426,427,432,433,434,435,438,439,440,441,444,445,450,451,456,457,462,463,468,469,480,481,482,483,484,485,486,487,488,489,492,493,504,505,506,507,510,511,512,513,516,517,528,529,534,535,540,541,577,578,579,580,581,583,584,585,586,587,589,590,591,593,601,602,603,604,605,607,608,609,613,614,615,616,617,625,626,627,629,631,632,633,634,635,637,638,639,640,672,673,676,677,678,679,680,681,682,683,684,685,686,687,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,720,721,722,723,726,727,728,729,732,733,734,768,770,771,773,774,776,777,780,792,794,795,798,800,801,804,816,822,828] := by decide +kernel
  rw [h]
  exact SparseTermEncoding.eq_of_same _ _ (by decide +kernel)

theorem value_eq (y : Fin 6 → ℝ) : packedValue y = value y (SixTwoSingletonData.stripped) := by
  rw [← decoded, SparseSectionSplitCommon.value_eq_sum, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl (fun j _ => (indexed_value y j).symm)

end OMA.MDO4.SparseSectionSplit21
