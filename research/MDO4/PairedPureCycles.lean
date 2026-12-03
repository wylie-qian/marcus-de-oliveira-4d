import MDO4.BudgetSymmetry
import MDO4.PairedMatchingReference

/-! A single paired Plücker test excludes the pure six-cycle chamber and its five-axis faces. -/
namespace OMA.MDO4.PairedPureCycles

open Matrix SpectralCubic
open PairedMatchingDiscriminant (discriminant)
open PairedMatchingReference (rectangleValue scoreDiscriminant)
open BlockGapCoordinates (ordinary exceptional ordinaryInt exceptionalInt)
open BlockGapRelabel (Mat rankTwoGap)
open BudgetSymmetry (BudgetOn)
open RelaxedOrders (permutation)
open SevenContactTarget (positiveSupport)
open scoped BigOperators Matrix

private def axes : Fin 6 → Fin 13 := ![7,8,9,10,11,12]

def support : Finset (Fin 13) := {7,8,9,10,11,12}

private def gap (x : Fin 6 → ℝ) (p : Fin 24) : ℝ := exceptional p + ∑ i, x i * ordinary (axes i) p
private def score (m : ℝ) (x : Fin 6 → ℝ) (p : Fin 24) : ℝ := m - gap x p

private def K (a b c d e f : ℝ) : ℝ :=
  1+a+b+c+d+e+f+(a+b)*(c+d+e+f)+(c+d)*(e+f)

private def P (a b c d e f : ℝ) : ℝ :=
  K a b c d e f+a*b*(1+c+d+e+f)+c*d*(1+a+b+e+f)+e*f*(1+a+b+c+d)+
    a*c*e+a*d*f+b*c*f+b*d*e

private theorem gap_vector (a b c d e f : ℝ) :
    gap ![a,b,c,d,e,f] = ![2,c+1,a+1,a+c+e+1,0,e+1,d+1,0,0,e,b,b+d+e+1,
      a+d+f+1,a,f+1,0,0,d,f,0,b+c+f+1,b+1,c,0] := by
  funext p
  fin_cases p <;>
    simp only [gap,axes,ordinary,ordinaryInt,exceptional,exceptionalInt,Fin.sum_univ_six,
      Matrix.cons_val_succ',Matrix.cons_val_zero',Matrix.cons_val] <;> norm_num <;> ring

private theorem basis_vector (a b c d e f : ℝ) :
    gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex =
      ![2,c+1,a+1,a+c+e+1,0,d+1,0,0,e,b,a+d+f+1,a,0,f] := by
  rw [gap_vector]
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 58000000 in
set_option maxRecDepth 16000 in
private theorem invariants (a b c d e f : ℝ) :
    quadratic (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) = 2*K a b c d e f ∧
    cubic (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) = 6*P a b c d e f := by
  rw [basis_vector]
  constructor <;> simp [quadratic,cubic,polar,K,P,ones,SpectralMatching.hessian,Matrix.mulVec,dotProduct,
    SpectralMatching.sum14,Matrix.cons_val] <;> ring

private theorem height (A : Mat) (hA : A.rank ≤ 2) (m a b c d e f : ℝ)
    (h : ∀ p, (products A p).re = score m ![a,b,c,d,e,f] p) : m*K a b c d e f = P a b c d e f := by
  have hs : (fun i => (coordinates A i).re) = m • (ones : Fin 14 → ℝ) -
      (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) := by
    funext i
    simpa only [coordinates,ones,Pi.sub_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul,mul_one,score] using
      h (SpectralMatching.basisIndex i)
  have hC := (real_constraints_of_rank_le_two A hA).1
  rw [hs,cubic_negShift,(invariants a b c d e f).1,(invariants a b c d e f).2] at hC
  nlinarith only [hC]

private def matrixRow : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
private def matrixCol : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2

private def scoreIndex : Fin 24 → Fin 24 := ![9,7,8,10,6,11,23,18,22,20,19,21,2,4,3,1,5,0,12,17,13,15,16,14]

private theorem scoreIndex_correct : ∀ p, permutation (scoreIndex p) =
    BlockGapRelabel.relabelPerm matrixRow matrixCol (permutation p) := by decide +kernel

private def rects (m a b c d e f : ℝ) : Fin 6 → ℝ :=
  let s := 1+c+e
  let r := d+f
  let G := b*s+c*e
  let L := b*r+d*f
  ![K a b c d e f,G+L+s+r+c*d+e*f-m*(s+r),L+f,L+d,-(G+s),-G]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem rects_eq (m a b c d e f : ℝ) (i : Fin 6) :
    rectangleValue (score m ![a,b,c,d,e,f] ∘ scoreIndex) i = rects m a b c d e f i := by
  fin_cases i <;>
    simp only [rects,K,PairedMatchingReference.rectangleValue,PairedMatchingReference.cellValue,
      PairedMatchingReference.expansion,gap_vector,score,scoreIndex,Function.comp_apply,
      Matrix.cons_val_succ',Matrix.cons_val_zero',Matrix.cons_val,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> norm_num <;> ring

/-- The sign is witnessed by a short polynomial in five nonnegative parameters. -/
private def remaining (b s t r w : ℝ) : ℝ :=
  b^2*s^2*r*w + b^2*s^2*w + b^2*s*t*r^2 + 4*b^2*s*t*r*w +
  b*s^2*r*w + b*s^2*w^2 + 6*b*s*t*r*w + 4*b*s*t*w^2 + 2*b*s*t*w +
  b*t^2*r^2 + 4*b*t^2*r*w + s*t*r*w + s*t*w^2 + t^2*r*w + t^2*w

private def residual (b s t r w : ℝ) : ℝ := b*s^2*w + s*t*w + b*s*t*r^2 + remaining b s t r w

private theorem residual_formula (b s t r w : ℝ) :
    let G := b*s+t
    let L := b*r+w
    (L^2+r*L+w)*(G^2+s*G)-(G*L+b*s*r-2*t*w)^2 = residual b s t r w := by
  dsimp [residual, remaining]
  ring

private theorem score_factor (m a b c d e f : ℝ) (h : m*K a b c d e f = P a b c d e f) :
    scoreDiscriminant (score m ![a,b,c,d,e,f] ∘ scoreIndex) =
      -4*residual b (1+c+e) (c*e) (d+f) (d*f) := by
  let s := 1+c+e
  let r := d+f
  let t := c*e
  let w := d*f
  let G := b*s+t
  let L := b*r+w
  have hmain : K a b c d e f * (G+L+s+r+c*d+e*f-m*(s+r)) - (L+f)*(L+d) - (G+s)*G =
      2*(G*L+b*s*r-2*t*w) := by
    rw [show K a b c d e f * (G+L+s+r+c*d+e*f-m*(s+r)) =
        K a b c d e f*(G+L+s+r+c*d+e*f) - (m*K a b c d e f)*(s+r) by ring, h]
    dsimp [G,L,s,t,r,w,K,P]
    ring
  unfold scoreDiscriminant
  simp only [rects_eq,rects,Matrix.cons_val]
  change discriminant (K a b c d e f*(G+L+s+r+c*d+e*f-m*(s+r))) ((L+f)*(L+d)) (-(G+s)*(-G)) = _
  rw [neg_mul_neg]
  rw [show ∀ A B C : ℝ, discriminant A B C = (A-B-C)^2-4*B*C by
    intros; unfold discriminant; ring, hmain]
  rw [show (L+f)*(L+d) = L^2+r*L+w by dsimp [r,w]; ring,
      show (G+s)*G = G^2+s*G by ring, ← residual_formula]
  change (2*(G*L+b*s*r-2*t*w))^2-4*(L^2+r*L+w)*(G^2+s*G) =
    -4*((L^2+r*L+w)*(G^2+s*G)-(G*L+b*s*r-2*t*w)^2)
  ring

private theorem residual_pos (b s t r w : ℝ) (hb : 0 ≤ b) (hs : 0 < s) (ht : 0 ≤ t)
    (hr : 0 ≤ r) (hw : 0 ≤ w) (ha : (0 < w ∧ (0 < b ∨ 0 < t)) ∨ (0 < b ∧ 0 < t ∧ 0 < r)) :
    0 < residual b s t r w := by
  have he : 0 ≤ remaining b s t r w := by unfold remaining; positivity
  have h₁ : 0 ≤ b*s^2*w := by positivity
  have h₂ : 0 ≤ s*t*w := by positivity
  have h₃ : 0 ≤ b*s*t*r^2 := by positivity
  unfold residual
  rcases ha with ⟨hw',hb'|ht'⟩ | ⟨hb',ht',hr'⟩
  · have h : 0 < b*s^2*w := by positivity
    linarith only [h,h₂,h₃,he]
  · have h : 0 < s*t*w := by positivity
    linarith only [h₁,h,h₃,he]
  · have h : 0 < b*s*t*r^2 := by positivity
    linarith only [h₁,h₂,h,he]

/-- All positive six-cycle scores and the stated boundary points have no rank-two lift. -/
theorem no_matching (A : Mat) (hA : A.rank ≤ 2) (m a b c d e f : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hanchor : (0 < d*f ∧ (0 < b ∨ 0 < c*e)) ∨ (0 < b ∧ 0 < c*e ∧ 0 < d+f))
    (h : ∀ p, (products A p).re = score m ![a,b,c,d,e,f] p) : False := by
  let B := A.submatrix matrixRow matrixCol
  have hB : B.rank ≤ 2 := (Matrix.rank_submatrix A matrixRow matrixCol).le.trans hA
  have he' (j : Fin 24) : (products B j).re = (score m ![a,b,c,d,e,f] ∘ scoreIndex) j := by
    change (∏ i, (A.submatrix matrixRow matrixCol) i (permutation j i)).re = score m ![a,b,c,d,e,f] (scoreIndex j)
    rw [BlockGapRelabel.prod_submatrix, ← scoreIndex_correct j]
    exact h (scoreIndex j)
  have hn := PairedMatchingReference.nonneg_of_rank_two B hB
  rw [funext he',score_factor _ _ _ _ _ _ _ (height A hA m a b c d e f h)] at hn
  have hp := residual_pos b (1+c+e) (c*e) (d+f) (d*f) hb (by positivity) (by positivity)
    (by positivity) (by positivity) hanchor
  linarith only [hn,hp]

private theorem two_coordinates (x : Fin 13 → ℝ) (hs : positiveSupport x ⊆ support)
    (hn : 5 ≤ (positiveSupport x).card) (i j : Fin 13) (hi : i ∈ support) (hj : j ∈ support)
    (hij : i ≠ j) : 0 < x i ∨ 0 < x j := by
  by_contra! h
  have hsub : positiveSupport x ⊆ (support.erase i).erase j := by
    intro k hk
    have hp : 0 < x k := by simpa [positiveSupport] using hk
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_erase.mpr ⟨?_,hs hk⟩⟩
    · exact fun h' => (not_lt_of_ge h.2) (h' ▸ hp)
    · exact fun h' => (not_lt_of_ge h.1) (h' ▸ hp)
  have hk := Finset.card_le_card hsub
  have hcard : support.card = 6 := by decide +kernel
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm,hj⟩),Finset.card_erase_of_mem hi,hcard] at hk
  omega

private theorem boundary_anchor (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : positiveSupport x ⊆ support) (hn : 5 ≤ (positiveSupport x).card) :
    (0 < x 10*x 12 ∧ (0 < x 8 ∨ 0 < x 9*x 11)) ∨
      (0 < x 8 ∧ 0 < x 9*x 11 ∧ 0 < x 10+x 12) := by
  have hp (i j : Fin 13) (hi : i ∈ support) (hj : j ∈ support) (hij : i ≠ j) :=
    two_coordinates x hs hn i j hi hj hij
  by_cases hd : 0 < x 10
  · by_cases hf : 0 < x 12
    · refine Or.inl ⟨mul_pos hd hf,?_⟩
      by_cases hb : 0 < x 8
      · exact Or.inl hb
      · exact Or.inr (mul_pos ((hp 9 8 (by decide) (by decide) (by decide)).resolve_right hb)
          ((hp 11 8 (by decide) (by decide) (by decide)).resolve_right hb))
    · exact Or.inr ⟨(hp 8 12 (by decide) (by decide) (by decide)).resolve_right hf,
        mul_pos ((hp 9 12 (by decide) (by decide) (by decide)).resolve_right hf)
          ((hp 11 12 (by decide) (by decide) (by decide)).resolve_right hf),add_pos_of_pos_of_nonneg hd (hx _)⟩
  · exact Or.inr ⟨(hp 8 10 (by decide) (by decide) (by decide)).resolve_right hd,
      mul_pos ((hp 9 10 (by decide) (by decide) (by decide)).resolve_right hd)
        ((hp 11 10 (by decide) (by decide) (by decide)).resolve_right hd),
      add_pos_of_nonneg_of_pos (hx _) ((hp 10 12 (by decide) (by decide) (by decide)).resolve_left hd)⟩

/-- Every five- or six-axis face of the pure cycle section passes the unitary budget. -/
theorem budgetOn_face (S : Finset (Fin 13)) (hs : S ⊆ support) (hn : 5 ≤ S.card) : BudgetOn S := by
  intro U A M μ x hA hμ hx hgap hS he
  have hxS : positiveSupport x ⊆ support := hS ▸ hs
  have hcount : 5 ≤ (positiveSupport x).card := hS ▸ hn
  have hsum (p : Fin 24) : (∑ i, x i * ordinary i p) = ∑ i ∈ support, x i * ordinary i p := by
    symm
    apply Finset.sum_subset (Finset.subset_univ support)
    intro i _ hi
    have hp : ¬ 0 < x i := fun h => hi (hxS (by simpa [positiveSupport] using h))
    rw [le_antisymm (le_of_not_gt hp) (hx i),zero_mul]
  let B : Mat := Matrix.diagonal (fun i : Fin 4 => if i = 0 then (↑(μ⁻¹) : ℂ) else 1) * A
  have hB : B.rank ≤ 2 := (Matrix.rank_mul_le_right _ _).trans hA
  have hscore (p : Fin 24) : (products B p).re = score (M/μ) ![x 7,x 8,x 9,x 10,x 11,x 12] p := by
    have hscale : products B p = (↑(μ⁻¹) : ℂ) * products A p := by
      simp [B,products,Matrix.diagonal_mul,Fin.prod_univ_four,mul_assoc]
    simp only [hscale,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,score]
    have hh := hgap p
    change M - (products A p).re = _ at hh
    rw [hsum] at hh
    have hge : gap ![x 7,x 8,x 9,x 10,x 11,x 12] p = exceptional p + ∑ i ∈ support, x i*ordinary i p := by
      simp [gap,axes,support,Fin.sum_univ_six,add_assoc]
    rw [hge]
    field_simp [hμ.ne']
    linarith only [hh, mul_comm μ (exceptional p + ∑ i ∈ support, x i * ordinary i p)]
  exact False.elim (no_matching B hB (M/μ) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12)
    (hx _) (hx _) (hx _) (hx _) (hx _) (boundary_anchor x hx hxS hcount) hscore)

theorem budgetOn : BudgetOn support := budgetOn_face support (fun _ h => h) (by decide +kernel)

end OMA.MDO4.PairedPureCycles
