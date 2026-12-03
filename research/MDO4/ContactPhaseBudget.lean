import MDO4.ContactRectangleIdentity
import MDO4.BudgetSymmetry
import MDO4.SectionSupportTable
import MDO4.SixSectionData

/-! Five closed six-axis sections are excluded by phases of rank-two bracket matchings.
Four use three pure-imaginary entries of a rank-one rectangle. The other also uses
the four-point Plücker relation. -/

namespace OMA.MDO4.ContactPhaseBudget

open scoped BigOperators Matrix
open Matrix
open BlockGapCoordinates (exceptional exceptionalInt ordinary ordinaryInt)
open BlockGapRelabel (Mat rankTwoGap)
open RelaxedOrders (permutation)
open SpectralCubic (products)
open SectionSupportTable (activeSet)

private def rowIndex : Fin 5 → Fin 103 := ![51,64,65,73,95]

private def support : Fin 5 → Finset (Fin 13) :=
  ![{0,3,4,5,7,10}, {0,3,4,7,10,11}, {0,3,4,7,10,12}, {0,3,5,7,10,12}, {3,4,5,7,10,12}]

/-- The five closed sections certified by bracket matching phases. -/
def cases : Finset (Fin 103) := {51,64,65,73,95}

private theorem row_index_checks :
    (∀ j ∈ cases, ∃ r, rowIndex r = j) ∧
    (∀ r, support r = activeSet (SixSectionData.axes (rowIndex r))) := by
  decide +kernel

private abbrev gapLT (r : Fin 5) (p q : Fin 24) : Prop :=
  exceptionalInt p < exceptionalInt q ∧ ∀ i ∈ support r, ordinaryInt i p ≤ ordinaryInt i q

private abbrev gapEQ (r : Fin 5) (p q : Fin 24) : Prop :=
  exceptionalInt p = exceptionalInt q ∧ ∀ i ∈ support r, ordinaryInt i p = ordinaryInt i q

private abbrev gapData (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ) : Prop :=
  ∀ p, rankTwoGap A M p = μ * (exceptional p + ∑ i, x i * ordinary i p)

private theorem gap_lt {r : Fin 5} {A : Mat} {M μ : ℝ} {x : Fin 13 → ℝ}
    (hg : gapData A M μ x) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i)
    (hzero : ∀ i ∉ support r, x i = 0) {p q : Fin 24} (hpq : gapLT r p q) :
    rankTwoGap A M p < rankTwoGap A M q := by
  have he : exceptional p < exceptional q := by
    change (exceptionalInt p : ℝ) < (exceptionalInt q : ℝ)
    exact_mod_cast hpq.1
  have ho : ∑ i, x i * ordinary i p ≤ ∑ i, x i * ordinary i q := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ support r
    · apply mul_le_mul_of_nonneg_left _ (hx i)
      change (ordinaryInt i p : ℝ) ≤ (ordinaryInt i q : ℝ)
      exact_mod_cast hpq.2 i hi
    · simp [hzero i hi]
  rw [hg, hg]
  exact mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le he ho) hμ

private theorem gap_eq {r : Fin 5} {A : Mat} {M μ : ℝ} {x : Fin 13 → ℝ}
    (hg : gapData A M μ x) (hzero : ∀ i ∉ support r, x i = 0)
    {p q : Fin 24} (hpq : gapEQ r p q) : rankTwoGap A M p = rankTwoGap A M q := by
  have ho : ∑ i, x i * ordinary i p = ∑ i, x i * ordinary i q := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ support r
    · simp [ordinary, hpq.2 i hi]
    · simp [hzero i hi]
  rw [hg, hg, ho, exceptional, hpq.1]
  rfl

-- A pair of permutation indices is stored as 24*p+q.
private def firstIndex (n : ℕ) : Fin 24 := Fin.ofNat 24 (n / 24)
private def lastIndex (n : ℕ) : Fin 24 := Fin.ofNat 24 n

private def entryWitness (r : Fin 5) (i j : Fin 4) : ℕ :=
  if r = 1 ∧ i = 2 ∧ j = 2 then 456 else
    (![![24,174,324,452], ![174,24,194,101], ![206,98,120,169], ![227,315,97,192]] :
      Fin 4 → Fin 4 → ℕ) i j

private def rowWitness : Fin 4 → Fin 4 → ℕ :=
  ![![0,169,194,219], ![169,0,97,98], ![194,97,0,24], ![219,98,24,0]]

private def colWitness : Fin 4 → Fin 4 → ℕ :=
  ![![0,169,198,374], ![169,0,101,97], ![198,101,0,24], ![374,97,24,0]]

private theorem entry_checks : ∀ (r : Fin 5) (i j : Fin 4),
    let n := entryWitness r i j
    gapLT r (firstIndex n) (lastIndex n) ∧
      permutation (firstIndex n) i = j ∧ permutation (lastIndex n) i = j := by
  decide +kernel

private theorem row_checks : ∀ (r : Fin 5) (i j : Fin 4), i ≠ j →
    let n := rowWitness i j
    gapLT r (firstIndex n) (lastIndex n) ∧
      permutation (lastIndex n) = permutation (firstIndex n) * Equiv.swap i j := by
  decide +kernel

private theorem col_checks : ∀ (r : Fin 5) (a b : Fin 4), a ≠ b →
    let n := colWitness a b
    gapLT r (firstIndex n) (lastIndex n) ∧
      permutation (lastIndex n) = Equiv.swap a b * permutation (firstIndex n) := by
  decide +kernel

private theorem ne_products_of_gap_lt (A : Mat) (M : ℝ) (p q : Fin 24)
    (h : rankTwoGap A M p < rankTwoGap A M q) : products A p ≠ products A q := by
  intro he
  change M - (products A p).re < M - (products A q).re at h
  rw [he] at h
  exact lt_irrefl _ h

private theorem entry_ne_zero {r : Fin 5} {A : Mat} {M μ : ℝ} {x : Fin 13 → ℝ}
    (hg : gapData A M μ x) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i)
    (hzero : ∀ i ∉ support r, x i = 0) (i j : Fin 4) : A i j ≠ 0 := by
  intro hj
  obtain ⟨hpq, hp, hq⟩ := entry_checks r i j
  apply ne_products_of_gap_lt _ _ _ _ (gap_lt hg hμ hx hzero hpq)
  have product_zero (p : Fin 24) (hp : permutation p i = j) : products A p = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hp, hj]
  exact (product_zero _ hp).trans (product_zero _ hq).symm

private def minor (A : Mat) (i j a b : Fin 4) : ℂ :=
  A i a * A j b - A i b * A j a

private theorem minor_ne_zero {r : Fin 5} {A : Mat} {M μ : ℝ} {x : Fin 13 → ℝ}
    (hg : gapData A M μ x) (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i)
    (hzero : ∀ i ∉ support r, x i = 0) (i j a b : Fin 4)
    (hij : i ≠ j) (hab : a ≠ b) : minor A i j a b ≠ 0 := by
  intro hm
  rcases ContactRectangleIdentity.symmetries_of_minor A hA i j a b hij hab
      (entry_ne_zero hg hμ hx hzero i a) (sub_eq_zero.mp hm) with hrow | hcol
  · obtain ⟨hpq, hperm⟩ := row_checks r i j hij
    apply ne_products_of_gap_lt _ _ _ _ (gap_lt hg hμ hx hzero hpq)
    change ContactRectangleIdentity.product A (permutation _) =
      ContactRectangleIdentity.product A (permutation _)
    rw [hperm, hrow]
  · obtain ⟨hpq, hperm⟩ := col_checks r a b hab
    apply ne_products_of_gap_lt _ _ _ _ (gap_lt hg hμ hx hzero hpq)
    change ContactRectangleIdentity.product A (permutation _) =
      ContactRectangleIdentity.product A (permutation _)
    rw [hperm, hcol]

private abbrev Left := Matrix (Fin 4) (Fin 2) ℂ
private abbrev Right := Matrix (Fin 2) (Fin 4) ℂ

private theorem exists_two_factors (A : Mat) (hA : A.rank ≤ 2) :
    ∃ (L : Left) (R : Right), A = L * R := by
  classical
  let W := LinearMap.range A.mulVecLin
  let B : Module.Basis (Fin A.rank) ℂ W := Module.finBasis ℂ W
  let v (j : Fin 4) : W := ⟨A.col j, by
    change A.col j ∈ LinearMap.range A.mulVecLin
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩⟩
  let L : Left := Matrix.of fun i k =>
    if hk : k.val < A.rank then (B ⟨k.val, hk⟩).val i else 0
  let R : Right := Matrix.of fun k j =>
    if hk : k.val < A.rank then B.repr (v j) ⟨k.val, hk⟩ else 0
  let e := Fin.castLEEmb hA
  refine ⟨L, R, ?_⟩
  ext i j
  have hs := congrArg (fun x : W => x.val i) (B.sum_repr (v j))
  change ((↑(∑ k, B.repr (v j) k • B k) : Fin 4 → ℂ) i) = A i j at hs
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at hs
  calc
    A i j = ∑ k : Fin A.rank, (B k).val i * B.repr (v j) k := by
      simpa only [mul_comm (B.repr (v j) _)] using hs.symm
    _ = ∑ k ∈ Finset.univ.map e, L i k * R k j := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro k _
      simp [L, R, e, Fin.castLEEmb]
    _ = (L * R) i j := by
      rw [Matrix.mul_apply]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have h : ¬ k.val < A.rank := fun hlt =>
        hk (Finset.mem_map.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [L, h]

private def rowBracket (L : Left) (i j : Fin 4) : ℂ :=
  L i 0 * L j 1 - L i 1 * L j 0

private def colBracket (R : Right) (a b : Fin 4) : ℂ :=
  R 0 a * R 1 b - R 0 b * R 1 a

private theorem minor_factor (L : Left) (R : Right) (i j a b : Fin 4) :
    minor (L * R) i j a b = rowBracket L i j * colBracket R a b := by
  simp [minor, rowBracket, colBracket, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private def shape : Fin 15 → Fin 8 → Fin 4 :=
  ![![0,1,2,3,2,0,3,1], ![0,1,0,3,2,2,3,1], ![0,2,2,3,1,0,3,1],
    ![0,2,2,3,1,1,3,0], ![0,2,1,3,1,2,3,0], ![0,2,0,3,1,2,3,1],
    ![0,3,2,3,1,0,2,1], ![0,3,2,3,1,1,2,0], ![0,3,1,3,1,2,2,0],
    ![0,3,0,3,1,2,2,1], ![1,3,2,3,0,1,2,0], ![1,3,0,3,0,1,2,2],
    ![1,2,0,2,0,3,3,1], ![1,3,0,2,0,3,2,1], ![2,3,0,2,0,3,1,1]]

private def plus : Fin 15 → Fin 24 := ![16,5,13,15,9,3,12,14,8,2,8,6,19,18,20]
private def minus : Fin 15 → Fin 24 := ![22,19,19,21,23,22,18,20,22,23,10,11,22,23,21]

private def matchValue (A : Mat) (k : Fin 15) : ℂ := products A (plus k) - products A (minus k)

private theorem shape_checks : ∀ k,
    let s := shape k
    permutation (plus k) (s 0) = s 2 ∧ permutation (plus k) (s 1) = s 3 ∧
    permutation (minus k) (s 0) = s 3 ∧ permutation (minus k) (s 1) = s 2 ∧
    permutation (plus k) (s 4) = s 5 ∧ permutation (minus k) (s 4) = s 5 ∧
    permutation (plus k) (s 6) = s 7 ∧ permutation (minus k) (s 6) = s 7 ∧
    Function.Bijective (![s 0,s 1,s 4,s 6] : Fin 4 → Fin 4) ∧ s 2 ≠ s 3 := by
  decide +kernel

private theorem match_factor (L : Left) (R : Right) (k : Fin 15) :
    let s := shape k
    matchValue (L * R) k = rowBracket L (s 0) (s 1) * colBracket R (s 2) (s 3) *
      (L * R) (s 4) (s 5) * (L * R) (s 6) (s 7) := by
  let s := shape k
  let A := L * R
  obtain ⟨hp0,hp1,hm0,hm1,hp2,hm2,hp3,hm3,hbij,_⟩ := shape_checks k
  let e := Equiv.ofBijective _ hbij
  have hp := Equiv.prod_comp e (fun i => A i (permutation (plus k) i))
  have hm := Equiv.prod_comp e (fun i => A i (permutation (minus k) i))
  change matchValue A k = _
  unfold matchValue products
  rw [← hp, ← hm, ← minor_factor L R]
  change (∏ i, A (e i) (permutation (plus k) (e i))) -
      (∏ i, A (e i) (permutation (minus k) (e i))) =
    minor A (s 0) (s 1) (s 2) (s 3) * A (s 4) (s 5) * A (s 6) (s 7)
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  change A (s 0) (permutation (plus k) (s 0)) * A (s 1) (permutation (plus k) (s 1)) *
    A (s 4) (permutation (plus k) (s 4)) * A (s 6) (permutation (plus k) (s 6)) -
      A (s 0) (permutation (minus k) (s 0)) * A (s 1) (permutation (minus k) (s 1)) *
    A (s 4) (permutation (minus k) (s 4)) * A (s 6) (permutation (minus k) (s 6)) = _
  rw [hp0,hp1,hp2,hp3,hm0,hm1,hm2,hm3]
  simp [minor]
  ring

private theorem match_re (A : Mat) (M : ℝ) (k : Fin 15) :
    (matchValue A k).re = rankTwoGap A M (minus k) - rankTwoGap A M (plus k) := by
  change (products A (plus k) - products A (minus k)).re =
    (M - (products A (minus k)).re) - (M - (products A (plus k)).re)
  rw [Complex.sub_re]
  ring

private theorem match_ne {r : Fin 5} {L : Left} {R : Right} {M μ : ℝ} {x : Fin 13 → ℝ}
    (hg : gapData (L * R) M μ x) (hA : (L * R).rank ≤ 2) (hμ : 0 < μ)
    (hx : ∀ i, 0 ≤ x i) (hzero : ∀ i ∉ support r, x i = 0) (k : Fin 15) :
    matchValue (L * R) k ≠ 0 := by
  let s := shape k
  obtain ⟨_,_,_,_,_,_,_,_,hin,hcol⟩ := shape_checks k
  have hrow : s 0 ≠ s 1 := fun h => (by decide : (0 : Fin 4) ≠ 1) (hin.injective h)
  rw [match_factor, ← minor_factor]
  exact mul_ne_zero (mul_ne_zero (minor_ne_zero hg hA hμ hx hzero _ _ _ _ hrow hcol)
    (entry_ne_zero hg hμ hx hzero _ _)) (entry_ne_zero hg hμ hx hzero _ _)

private theorem pure_rectangle (u v w z : ℂ) (hz : z ≠ 0)
    (hv : v.re = 0) (hw : w.re = 0) (hp : z.re = 0) (h : u*z = v*w) : u.re = 0 := by
  have hi := congrArg Complex.im h
  simp only [Complex.mul_im, hv, hw, hp, zero_mul, mul_zero, add_zero] at hi
  apply (mul_eq_zero.mp hi).resolve_right
  intro hi
  exact hz (Complex.ext (by simpa using hp) (by simpa using hi))

private theorem pure_quotient (u v : ℂ) (hu : u.re = 0) (hv : v.re = 0) :
    (u/v).im = 0 := by
  simp [Complex.div_im, hu, hv]

private theorem real_rectangle (u v w z : ℂ) (hw : w ≠ 0)
    (hphase : (u/w).im = 0) (hrect : u*z = v*w) : u.re*z.re = v.re*w.re := by
  have hu : u = (u/w)*w := (div_mul_cancel₀ u hw).symm
  have hv : v = (u/w)*z := by
    apply mul_right_cancel₀ hw
    calc
      v*w = u*z := hrect.symm
      _ = ((u/w)*w)*z := congrArg (fun a => a*z) hu
      _ = ((u/w)*z)*w := by ring
  have hu' : u.re = (u/w).re * w.re := by
    simpa only [Complex.mul_re, hphase, zero_mul, sub_zero] using congrArg Complex.re hu
  have hv' : v.re = (u/w).re * z.re := by
    simpa only [Complex.mul_re, hphase, zero_mul, sub_zero] using congrArg Complex.re hv
  rw [hu', hv']
  ring

private theorem quotient_two (a b c d e f : ℂ) (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (h : a*d*f = b*c*e) : a/b = (c/d)*(e/f) := by
  field_simp [hb, hd, hf]
  linear_combination h

private theorem quotient_three (a b c d e f g h : ℂ)
    (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hh : h ≠ 0)
    (he : a*d*f*h = b*c*e*g) : a/b = (c/d)*(e/f)*(g/h) := by
  field_simp [hb, hd, hf, hh]
  linear_combination he

private theorem direct_product (L : Left) (R : Right) :
    let z := matchValue (L * R)
    z 3 * z 8 = z 4 * z 7 := by
  dsimp only
  simp [match_factor, shape]
  ring

private def planeProducts (L : Left) : Fin 3 → ℂ :=
  ![rowBracket L 0 1 * rowBracket L 2 3, rowBracket L 0 2 * rowBracket L 1 3,
    rowBracket L 0 3 * rowBracket L 1 2]

private theorem plane_relation (L : Left) : planeProducts L 1 = planeProducts L 0 + planeProducts L 2 := by
  simp [planeProducts, rowBracket]
  ring

private theorem special_products (L : Left) (R : Right) :
    let z := matchValue (L * R)
    let t := planeProducts L
    t 0 * z 7 * z 12 = t 2 * z 0 * z 14 ∧
    z 2 * t 0 * z 7 * z 13 = z 6 * t 1 * z 0 * z 14 ∧
    z 2 * z 9 = z 5 * z 6 := by
  dsimp only
  constructor
  · simp [match_factor, shape, planeProducts]
    ring
  · constructor
    · simp [match_factor, shape, planeProducts]
      ring
    · simp [match_factor, shape]
      ring

private theorem direct_checks : ∀ r : Fin 5, r ≠ 1 →
    gapLT r (plus 3) (minus 3) ∧
    (∀ k ∈ ({4,7,8} : Finset (Fin 15)), gapEQ r (minus k) (plus k)) := by
  decide +kernel

private theorem special_pure_checks : ∀ k ∈ ({0,7,12,13,14} : Finset (Fin 15)),
    gapEQ 1 (minus k) (plus k) := by
  decide +kernel

private def specialIndex : Fin 4 → Fin 15 := ![2,5,6,9]
private def specialOffset : Fin 4 → ℤ := ![0,-1,-1,-1]
private def specialMask : Fin 4 → Finset (Fin 13) := ![{7},{3,7,11},{7,10},{3,7}]

private theorem special_values_check :
    (∀ a, exceptionalInt (minus (specialIndex a)) - exceptionalInt (plus (specialIndex a)) =
      specialOffset a) ∧
    (∀ a i, i ∈ support 1 →
      ordinaryInt i (minus (specialIndex a)) - ordinaryInt i (plus (specialIndex a)) =
        if i ∈ specialMask a then -1 else 0) ∧
    (∀ a, specialMask a ⊆ support 1) := by
  decide +kernel

private theorem special_values {A : Mat} {M μ : ℝ} {x : Fin 13 → ℝ}
    (hg : gapData A M μ x) (hzero : ∀ i ∉ support 1, x i = 0) (a : Fin 4) :
    (matchValue A (specialIndex a)).re = μ * ((specialOffset a : ℝ) - ∑ i ∈ specialMask a, x i) := by
  obtain ⟨he,hm,hs⟩ := special_values_check
  let k := specialIndex a
  have he' : exceptional (minus k) - exceptional (plus k) = (specialOffset a : ℝ) := by
    change (exceptionalInt (minus (specialIndex a)) : ℝ) -
      (exceptionalInt (plus (specialIndex a)) : ℝ) = _
    exact_mod_cast he a
  have ho : (∑ i, x i * (ordinary i (minus k) - ordinary i (plus k))) =
      -(∑ i ∈ specialMask a, x i) := by
    rw [← Finset.sum_neg_distrib]
    have H : specialMask a = Finset.univ.filter (fun i => i ∈ specialMask a) := by ext i; simp
    rw [H, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ support 1
    · have hh : ordinary i (minus k) - ordinary i (plus k) =
          ((if i ∈ specialMask a then -1 else 0 : ℤ) : ℝ) := by
        change (ordinaryInt i (minus (specialIndex a)) : ℝ) -
          (ordinaryInt i (plus (specialIndex a)) : ℝ) = _
        exact_mod_cast hm a i hi
      split_ifs at hh ⊢ <;> simp [hh]
    · have hni : i ∉ specialMask a := fun h => hi (hs a h)
      simp [hni, hzero i hi]
  rw [match_re, hg, hg, ← mul_sub, add_sub_add_comm, he']
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  rw [ho]
  ring

private theorem no_direct {r : Fin 5} (hr : r ≠ 1) (L : Left) (R : Right)
    {M μ : ℝ} {x : Fin 13 → ℝ} (hA : (L * R).rank ≤ 2)
    (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i) (hg : gapData (L * R) M μ x)
    (hzero : ∀ i ∉ support r, x i = 0) : False := by
  obtain ⟨hlt,hpure⟩ := direct_checks r hr
  have hre (k : Fin 15) (hk : k ∈ ({4,7,8} : Finset (Fin 15))) :
      (matchValue (L * R) k).re = 0 := by
    rw [match_re, gap_eq hg hzero (hpure k hk), sub_self]
  have hz := pure_rectangle _ _ _ _ (match_ne hg hA hμ hx hzero 8)
    (hre 4 (by decide)) (hre 7 (by decide)) (hre 8 (by decide)) (direct_product L R)
  rw [match_re] at hz
  exact (gap_lt hg hμ hx hzero hlt).ne (sub_eq_zero.mp hz).symm

private theorem no_special (L : Left) (R : Right)
    {M μ : ℝ} {x : Fin 13 → ℝ} (hA : (L * R).rank ≤ 2)
    (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i) (hg : gapData (L * R) M μ x)
    (hzero : ∀ i ∉ support 1, x i = 0) : False := by
  let z := matchValue (L * R)
  let t := planeProducts L
  have hz (k : Fin 15) : z k ≠ 0 := match_ne hg hA hμ hx hzero k
  have hre (k : Fin 15) (hk : k ∈ ({0,7,12,13,14} : Finset (Fin 15))) : (z k).re = 0 := by
    change (matchValue (L * R) k).re = 0
    rw [match_re, gap_eq hg hzero (special_pure_checks k hk), sub_self]
  have hb (i j : Fin 4) (hij : i ≠ j) : rowBracket L i j ≠ 0 := by
    intro hm
    exact minor_ne_zero hg hA hμ hx hzero i j 0 1 hij (by decide)
      (by rw [minor_factor, hm, zero_mul])
  have ht₀ : t 0 ≠ 0 := mul_ne_zero (hb 0 1 (by decide)) (hb 2 3 (by decide))
  have ht₂ : t 2 ≠ 0 := mul_ne_zero (hb 0 3 (by decide)) (hb 1 2 (by decide))
  obtain ⟨h₁,h₂,h₃⟩ := special_products L R
  have e₁ : t 0 / t 2 = (z 0 / z 7)*(z 14 / z 12) :=
    quotient_two _ _ _ _ _ _ ht₂ (hz 7) (hz 12) h₁
  have e₂ : z 2 / z 6 = (t 1 / t 0)*(z 0 / z 7)*(z 14 / z 13) :=
    quotient_three _ _ _ _ _ _ _ _ (hz 6) ht₀ (hz 7) (hz 13) h₂
  have he (i j : Fin 15) (hi : i ∈ ({0,7,12,13,14} : Finset (Fin 15)))
      (hj : j ∈ ({0,7,12,13,14} : Finset (Fin 15))) : (z i / z j).im = 0 :=
    pure_quotient _ _ (hre i hi) (hre j hj)
  have he₀ : (z 0 / z 7).im = 0 := he 0 7 (by decide) (by decide)
  have he₁ : (z 14 / z 12).im = 0 := he 14 12 (by decide) (by decide)
  have he₂ : (z 14 / z 13).im = 0 := he 14 13 (by decide) (by decide)
  have hp₁ : (t 0 / t 2).im = 0 := by
    rw [e₁, Complex.mul_im, he₀, he₁, mul_zero, zero_mul, add_zero]
  have hp₂ : (t 2 / t 0).im = 0 := by
    rw [← inv_div, Complex.inv_im, hp₁]
    simp
  have hp₃ : (t 1 / t 0).im = 0 := by
    rw [show t 1 = t 0 + t 2 from plane_relation L, add_div, div_self ht₀, Complex.add_im, hp₂]
    simp
  have hp₄ : (z 2 / z 6).im = 0 := by
    simp only [e₂, Complex.mul_im, hp₃, he₀, he₂, mul_zero, zero_mul, add_zero]
  have hw := real_rectangle _ _ _ _ (hz 6) hp₄ h₃
  have h₀ : (z 2).re = -μ * x 7 := by
    simpa [z, specialIndex, specialOffset, specialMask] using special_values hg hzero 0
  have h₁ : (z 5).re = -μ * (1 + x 3 + x 7 + x 11) := by
    rw [show (z 5).re = _ from special_values hg hzero 1]
    simp (disch := decide) [specialOffset, specialMask, Finset.sum_insert]
    ring
  have h₂ : (z 6).re = -μ * (1 + x 7 + x 10) := by
    rw [show (z 6).re = _ from special_values hg hzero 2]
    simp (disch := decide) [specialOffset, specialMask, Finset.sum_insert]
    ring
  have h₃ : (z 9).re = -μ * (1 + x 3 + x 7) := by
    rw [show (z 9).re = _ from special_values hg hzero 3]
    simp (disch := decide) [specialOffset, specialMask, Finset.sum_insert]
    ring
  rw [h₀,h₁,h₂,h₃] at hw
  have heq : μ^2*((1+x 3+x 7)*(1+x 10)+x 11*(1+x 7+x 10)) = 0 := by
    linear_combination -hw
  have hx₃ := hx 3
  have hx₇ := hx 7
  have hx₁₀ := hx 10
  have hx₁₁ := hx 11
  have hpos : 0 < μ^2*((1+x 3+x 7)*(1+x 10)+x 11*(1+x 7+x 10)) := by positivity
  exact hpos.ne' heq

/-- The five phase certificates rule out rank-two matching realizations on the closed sections. -/
theorem no_matching_gap (r : Fin 5) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i) (hg : gapData A M μ x)
    (hzero : ∀ i ∉ support r, x i = 0) : False := by
  obtain ⟨L,R,rfl⟩ := exists_two_factors A hA
  by_cases hr : r = 1
  · subst r
    exact no_special L R hA hμ hx hg hzero
  · exact no_direct hr L R hA hμ hx hg hzero

/-- The five phase exclusions cover all subfaces, regardless of the unitary costs. -/
theorem budgetOn_subset (j : Fin 103) (hj : j ∈ cases) {S : Finset (Fin 13)}
    (hS : S ⊆ activeSet (SixSectionData.axes j)) : BudgetSymmetry.BudgetOn S := by
  obtain ⟨r,rfl⟩ := row_index_checks.1 j hj
  intro _ A M μ x hA hμ hx hg hsupp _
  exfalso
  apply no_matching_gap r A M μ x hA hμ hx hg
  intro i hi
  apply le_antisymm _ (hx i)
  apply le_of_not_gt
  intro hp
  apply hi
  rw [row_index_checks.2]
  apply hS
  rw [← hsupp]
  simpa [SevenContactTarget.positiveSupport] using hp

theorem budgetOn (j : Fin 103) (hj : j ∈ cases) :
    BudgetSymmetry.BudgetOn (activeSet (SixSectionData.axes j)) :=
  budgetOn_subset j hj (Finset.Subset.refl _)

end OMA.MDO4.ContactPhaseBudget
