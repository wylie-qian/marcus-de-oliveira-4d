import MDO4.ProductCone

/-! A real permutation-product array of a complex matrix of rank at most two
has a representative with real entries. -/

namespace OMA.MDO4.RealProducts

open scoped BigOperators
open Matrix ProductCone

private inductive Walk (r : Label) : Label → Type
  | start : Walk r r
  | snoc {i : Label} (w : Walk r i) (j : Label) : Walk r j

private noncomputable def Walk.value (A : Mat) {r : Label} : {j : Label} → Walk r j → ℂ
  | _, .start => 1
  | _, .snoc (i := i) w j => w.value A * A i j

private def Walk.join {r i : Label} (w : Walk r i) : {j : Label} → Walk i j → Walk r j
  | _, .start => w
  | _, .snoc v j => .snoc (w.join v) j

private theorem Walk.value_join (A : Mat) {r i j : Label} (w : Walk r i) (v : Walk i j) :
    (w.join v).value A = w.value A * v.value A := by
  induction v with
  | start => simp [Walk.join,Walk.value]
  | snoc v k ih => simp only [Walk.join,Walk.value,ih,mul_assoc]

private def RealValue (z : ℂ) := ∃ x : ℝ, z = (x : ℂ)

private theorem realValue_iff (z : ℂ) : RealValue z ↔ z.im = 0 := by
  constructor
  · rintro ⟨x,rfl⟩; rfl
  · intro h
    exact ⟨z.re,Complex.ext rfl h⟩

private theorem walk_representative (A : Mat) (hd : ∀ i, A i i = 1)
    (hr : ∀ s, RealValue (products A s)) {i j : Label} (w : Walk i j) :
    ∃ (k : Fin 16) (b : ℝ), pathSource j k = i ∧ w.value A = pathProduct A j k * (b : ℂ) := by
  induction w with
  | start => exact ⟨0,1,(empty_path A _).1,by simp [Walk.value,(empty_path A _).2]⟩
  | @snoc v walk j ih =>
    obtain ⟨k,b,hk,hb⟩ := ih
    obtain ⟨l,s,hl,hs⟩ := extend_path_product A hd v j k
    obtain ⟨a,ha⟩ := hr s
    refine ⟨l,a*b,hl.trans hk,?_⟩
    calc
      (walk.snoc j).value A = (pathProduct A v k*A v j)*(b : ℂ) := by rw [Walk.value,hb]; ring
      _ = pathProduct A j l * ((a*b : ℝ) : ℂ) := by rw [hs,ha]; push_cast; ring

private theorem closed_walk_real (A : Mat) (hd : ∀ i, A i i = 1)
    (hr : ∀ s, RealValue (products A s)) {i : Label} (w : Walk i i) : RealValue (w.value A) := by
  obtain ⟨k,b,hk,hb⟩ := walk_representative A hd hr w
  exact ⟨b,by simpa only [pathProduct_of_same_source A _ _ hk,one_mul] using hb⟩

private def Reach (A : Mat) (i j : Label) := ∃ w : Walk i j, w.value A ≠ 0

private theorem real_of_strong (A : Mat) (hd : ∀ i, A i i = 1)
    (hr : ∀ s, RealValue (products A s)) (hstrong : ∀ i j, Reach A i j) :
    ∃ B : Mat, B.rank ≤ A.rank ∧ products B = products A ∧ ∀ i j, (B i j).im = 0 := by
  classical
  choose p hp using fun i => hstrong 0 i
  choose q hq using fun i => hstrong i 0
  let d i := (p i).value A
  let B : Mat := diagonal d * A * diagonal (fun j => (d j)⁻¹)
  have hdprod : (∏ i, d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  refine ⟨B,(rank_mul_le_left _ _).trans (rank_mul_le_right _ _),?_,?_⟩
  · funext s
    simp only [B,products,mul_diagonal,diagonal_mul,Finset.prod_mul_distrib,
      Finset.prod_inv_distrib,Equiv.prod_comp s d]
    field_simp
  · intro i j
    obtain ⟨v,hv⟩ := closed_walk_real A hd hr (((p i).snoc j).join (q j))
    obtain ⟨t,ht⟩ := closed_walk_real A hd hr ((p j).join (q j))
    simp only [Walk.value_join,Walk.value] at hv ht
    apply (realValue_iff _).mp
    refine ⟨v/t,?_⟩
    simp only [B,mul_diagonal,diagonal_mul,d,Complex.ofReal_div,← hv,← ht]
    field_simp [hp j,hq j]

private theorem minor_zero (A : Mat) (hr : A.rank ≤ 2) (p q : Fin 3 → Label) :
    (A.submatrix p q).det = 0 := by
  by_contra hn
  have hfull : (A.submatrix p q).rank = 3 := by simpa using Matrix.rank_of_det_ne_zero hn
  have hsmall := (Matrix.rank_submatrix_le A p q).trans hr
  omega

private theorem preserves_cut {S : Finset Label} (s : Perm) (h : ∀ i ∈ S, s i ∈ S) :
    ∀ i, i ∈ S ↔ s i ∈ S := by
  classical
  have he : S.image s = S := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr h)
    (by rw [Finset.card_image_of_injective _ s.injective])
  intro i
  refine ⟨h i,fun hi => ?_⟩
  have hx : s i ∈ S.image s := he.symm ▸ hi
  simpa only [Finset.mem_image,Equiv.apply_eq_iff_eq,exists_eq_right] using hx

private theorem real_of_cut (A : Mat) (hr : A.rank ≤ 2) (hd : ∀ i, A i i = 1)
    (S : Finset Label) {r t : Label} (hrS : r ∈ S) (htS : t ∉ S)
    (hz : ∀ i ∈ S, ∀ j ∉ S, A i j = 0) :
    ∃ B : Mat, B.rank ≤ 2 ∧ products B = products A ∧ ∀ i j, (B i j).im = 0 := by
  classical
  let a (i : Label) := A i (if i ∈ S then r else t)
  let b (i : Label) := A (if i ∈ S then r else t) i
  have factor (i j : Label) (h : i ∈ S ↔ j ∈ S) : A i j = a i * b j := by
    by_cases hi : i ∈ S
    · have hj := h.mp hi
      have det := minor_zero A hr ![i,r,t] ![j,r,t]
      rw [Matrix.det_fin_three] at det
      simp [submatrix_apply,hd,hz i hi t htS,hz r hrS t htS] at det
      simpa [a,b,hi,hj] using sub_eq_zero.mp det
    · have hj : j ∉ S := fun h' => hi (h.mpr h')
      have det := minor_zero A hr ![i,t,r] ![j,t,r]
      rw [Matrix.det_fin_three] at det
      simp [submatrix_apply,hd,hz r hrS j hj,hz r hrS t htS] at det
      simpa [a,b,hi,hj] using sub_eq_zero.mp det
  let L : Matrix Label (Fin 2) ℂ := fun i => if i ∈ S then ![1,0] else ![0,1]
  let B : Mat := L * L.transpose
  have hentry (i j : Label) : B i j = if (i ∈ S ↔ j ∈ S) then 1 else 0 := by
    change (L * L.transpose) i j = _
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    change L i 0 * L j 0 + L i 1 * L j 1 = _
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [L,hi,hj]
  refine ⟨B,(rank_mul_le_left _ _).trans (by simpa using L.rank_le_card_width),?_,?_⟩
  · funext s
    by_cases hmap : ∀ i ∈ S, s i ∈ S
    · have hinv := preserves_cut s hmap
      have ha (i : Label) : a i * b i = 1 := (factor i i Iff.rfl).symm.trans (hd i)
      have hp : products A s = 1 := by
        calc
          products A s = ∏ i, a i*b (s i) := Finset.prod_congr rfl fun i _ => factor i (s i) (hinv i)
          _ = ∏ i, a i*b i := by simp only [Finset.prod_mul_distrib,Equiv.prod_comp s b]
          _ = 1 := by simp [ha]
      rw [hp]
      have hb (i : Label) : B i (s i) = 1 := (hentry i (s i)).trans (if_pos (hinv i))
      simp only [products,hb,Finset.prod_const_one]
    · push Not at hmap
      obtain ⟨i,hi,hn⟩ := hmap
      have hzB : B i (s i) = 0 := by simp [hentry,hi,hn]
      have h0 (M : Mat) (h : M i (s i) = 0) : products M s = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h
      rw [h0 B hzB,h0 A (hz i hi _ hn)]
  · intro i j
    rw [hentry]
    split <;> rfl

private theorem real_of_normalized (A : Mat) (hr : A.rank ≤ 2) (hd : ∀ i, A i i = 1)
    (hreal : ∀ s, RealValue (products A s)) :
    ∃ B : Mat, B.rank ≤ 2 ∧ products B = products A ∧ ∀ i j, (B i j).im = 0 := by
  classical
  by_cases strong : ∀ i j, Reach A i j
  · obtain ⟨B,hB,he,hv⟩ := real_of_strong A hd hreal strong
    exact ⟨B,hB.trans hr,he,hv⟩
  push Not at strong
  obtain ⟨r,t,ht⟩ := strong
  let S := Finset.univ.filter fun i => Reach A r i
  have mem (i : Label) : i ∈ S ↔ Reach A r i := by simp [S]
  have rr : Reach A r r := ⟨Walk.start,one_ne_zero⟩
  apply real_of_cut A hr hd S ((mem r).mpr rr) (fun h => ht ((mem t).mp h))
  intro i hi j hj
  by_contra h
  obtain ⟨w,hw⟩ := (mem i).mp hi
  exact hj ((mem j).mpr ⟨w.snoc j,mul_ne_zero hw h⟩)

/-- Every real matching array of a complex rank-at-most-two matrix admits
a rank-at-most-two representative all of whose entries are real. -/
theorem exists_real_representative (A : Mat) (hr : A.rank ≤ 2)
    (hreal : ∀ s, (products A s).im = 0) :
    ∃ B : Mat, B.rank ≤ 2 ∧ products B = products A ∧ ∀ i j, (B i j).im = 0 := by
  classical
  by_cases hall : ∀ s, products A s = 0
  · refine ⟨0,by simp,?_,by simp⟩
    funext s
    rw [hall s]
    simp [products]
  push Not at hall
  obtain ⟨s,hs⟩ := hall
  let P := A.submatrix (Equiv.refl Label) s
  let d (i : Label) := P i i
  have hd : (∏ i, d i) = products A s := rfl
  have hdn : (∏ i, d i) ≠ 0 := hd ▸ hs
  let C : Mat := diagonal (fun i => (d i)⁻¹) * P
  have hCd (i : Label) : C i i = 1 := by
    have hn := Finset.prod_ne_zero_iff.mp hdn i (Finset.mem_univ i)
    exact (diagonal_mul ..).trans (inv_mul_cancel₀ hn)
  have hCp (v : Perm) : products C v = (∏ i, d i)⁻¹ * products A (v.trans s) := by
    simp only [products,C,diagonal_mul,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
    rfl
  obtain ⟨z,hz⟩ := (realValue_iff _).mpr (hreal s)
  have hnormal (v : Perm) : RealValue (products C v) := by
    obtain ⟨w,hw⟩ := (realValue_iff _).mpr (hreal (v.trans s))
    exact ⟨z⁻¹*w,by rw [hCp,hd,hz,hw]; push_cast; rfl⟩
  have hPr : P.rank = A.rank := Matrix.rank_submatrix A (Equiv.refl _) s
  obtain ⟨D,hD,hEq,hDr⟩ := real_of_normalized C ((rank_mul_le_right _ _).trans (hPr.le.trans hr)) hCd hnormal
  let a (i : Label) : ℂ := if i = 0 then ∏ k, d k else 1
  have ha : ∏ i, a i = ∏ k, d k := by simp [a]
  let B : Mat := (diagonal a * D).submatrix (Equiv.refl _) s.symm
  refine ⟨B,(rank_submatrix _ (Equiv.refl _) s.symm).le.trans ((rank_mul_le_right _ _).trans hD),?_,?_⟩
  · funext v
    change (∏ i, (diagonal a * D) i ((v.trans s.symm) i)) = products A v
    simp only [diagonal_mul,Finset.prod_mul_distrib,ha]
    change (∏ i, d i) * products D (v.trans s.symm) = products A v
    rw [hEq,hCp,← mul_assoc,mul_inv_cancel₀ hdn,one_mul]
    congr 1
    ext i
    simp
  · intro i j
    change ((diagonal a * D) i (s.symm j)).im = 0
    rw [diagonal_mul]
    by_cases hi : i = 0
    · simp [a,hi,hd,hz,Complex.mul_im,hDr]
    · simp [a,hi,hDr]

end OMA.MDO4.RealProducts
