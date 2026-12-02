import MDO4.PrincipalTriangleDomain
import Mathlib.Analysis.Convex.PathConnected

/-! Connectedness of the base for the single-principal crossed triangle. -/

namespace OMA.MDO4.SixChamberTriangleDomain

open Matrix Set
open scoped BigOperators

noncomputable section

def merged (a b c e : ℝ) : ℝ := b+c+e-a*(b+c)*e

def shifted (a b c e : ℝ) : ℝ := (1+b)*(1+c+a)+e*(1-b*(c+a))

def size (a b c : ℝ) : ℝ := 1+a+b+c+a*b+a*c+b*c

def discriminant (a b c : ℝ) : ℝ := a^2+b^2+c^2-2*(a*b+a*c+b*c)

def leading (a b c e : ℝ) : ℝ := size a b c+e*discriminant a b c

structure Admissible (a b c e : ℝ) : Prop where
  merged_nonneg : 0 ≤ merged a b c e
  left_pos : 0 < shifted a b c e
  right_pos : 0 < shifted a c b e

private def Y (a b c u : ℝ) : ℝ := u^2+(a+b+c)*u+(a*b+a*c+b*c)

private theorem y_pos {a b c u : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) :
    0 < Y a b c u := by unfold Y; positivity

private theorem size_eq (a b c : ℝ) : size a b c = Y a b c 1 := by unfold size Y; ring

private theorem y_mono {a b c u : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 1 ≤ u) :
    Y a b c 1 ≤ Y a b c u := by
  unfold Y
  have hs := mul_nonneg (add_nonneg (add_nonneg ha.le hb.le) hc.le) (sub_nonneg.mpr hu)
  have ht := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u+1 by linarith only [hu])
  nlinarith only [hs,ht]

private theorem merged_shrink {a b c e u : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (hu : 1 ≤ u) (h : 0 ≤ merged a b c e) :
    0 ≤ merged (a/u) (b/u) (c/u) (e*Y a b c u/Y a b c 1) := by
  let s := b+c
  let m := a*b+a*c+b*c
  let K := Y a b c 1
  let L := Y a b c u
  have hp : 0 < u := zero_lt_one.trans_le hu
  have hs : 0 < s := add_pos hb hc
  have hK : 0 < K := y_pos ha hb hc zero_lt_one
  have hL : 0 < L := y_pos ha hb hc hp
  have hIdentity : merged (a/u) (b/u) (c/u) (e*L/K)*(u^2*K) =
      s*u*K+e*L*(u^2-a*s) := by
    dsimp only [merged,s]
    field_simp [hp.ne',hK.ne']
    ring
  apply nonneg_of_mul_nonneg_right _ (mul_pos (sq_pos_of_pos hp) hK)
  rw [mul_comm (u^2*K),hIdentity]
  by_cases hcase : a*s ≤ u^2
  · exact add_nonneg (mul_nonneg (mul_nonneg hs.le hp.le) hK.le)
      (mul_nonneg (mul_nonneg he.le hL.le) (sub_nonneg.mpr hcase))
  have hlt : u^2 < a*s := lt_of_not_ge hcase
  have hBB : a*s ≤ m := by dsimp only [m,s]; nlinarith only [mul_nonneg hb.le hc.le]
  have hU₂ : u ≤ u^2 := by nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hu)]
  have hRight : L ≤ u*K := by
    have hnn := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (hU₂.trans (hlt.le.trans hBB)))
    dsimp only [K,L,Y]
    dsimp only [m] at hnn
    nlinarith only [hnn]
  have hFirst : e*(a*s-u^2) ≤ s := by
    have hOne : 1 ≤ u^2 := hu.trans hU₂
    have hDecr := mul_le_mul_of_nonneg_left (sub_le_sub_left hOne (a*s)) he.le
    unfold merged at h
    dsimp only [s] at hDecr ⊢
    nlinarith only [hDecr,h]
  have hAll := (mul_le_mul_of_nonneg_right hFirst hL.le).trans (mul_le_mul_of_nonneg_left hRight hs.le)
  nlinarith only [hAll]

private theorem shifted_shrink {a b c e u : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (hu : 1 ≤ u) (h : 0 < shifted a b c e) :
    0 < shifted (a/u) (b/u) (c/u) (e*Y a b c u/Y a b c 1) := by
  let B := b*(c+a)
  let m := a*c
  let K := Y a b c 1
  let L := Y a b c u
  have hp : 0 < u := zero_lt_one.trans_le hu
  have hK : 0 < K := y_pos ha hb hc zero_lt_one
  have hL : 0 < L := y_pos ha hb hc hp
  have hm : 0 < m := mul_pos ha hc
  have hKL : K ≤ L := y_mono ha hb hc hu
  have hLm : 0 < L-m := by
    dsimp only [L,Y,m]
    nlinarith only [sq_pos_of_pos hp, mul_pos (add_pos (add_pos ha hb) hc) hp,
      mul_pos ha hb,mul_pos hb hc]
  have hIdentity : shifted (a/u) (b/u) (c/u) (e*L/K)*(u^2*K) =
      (L-m)*K+e*L*(u^2-B) := by
    dsimp only [shifted,L,Y,B,m]
    field_simp [hp.ne',hK.ne']
    ring
  apply pos_of_mul_pos_right _ (mul_pos (sq_pos_of_pos hp) hK).le
  rw [mul_comm (u^2*K),hIdentity]
  by_cases hcase : B ≤ u^2
  · exact add_pos_of_pos_of_nonneg (mul_pos hLm hK)
      (mul_nonneg (mul_nonneg he.le hL.le) (sub_nonneg.mpr hcase))
  have hFirst : e*(B-u^2) < K-m := by
    have hU₂ : 1 ≤ u^2 := by
      simpa only [one_pow] using (sq_le_sq₀ zero_le_one hp.le).mpr hu
    have hDecr := mul_le_mul_of_nonneg_left (sub_le_sub_left hU₂ B) he.le
    unfold shifted at h
    dsimp only [B,K,Y,m] at hDecr ⊢
    nlinarith only [hDecr,h]
  have hRight : (K-m)*L ≤ (L-m)*K := by
    nlinarith only [mul_nonneg hm.le (sub_nonneg.mpr hKL)]
  have hAll := (mul_lt_mul_of_pos_right hFirst hL).trans_le hRight
  nlinarith only [hAll]

private theorem y_swap (a b c u : ℝ) : Y a c b u = Y a b c u := by unfold Y; ring

private theorem admissible_shrink {a b c e u : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (hu : 1 ≤ u) (h : Admissible a b c e) :
    Admissible (a/u) (b/u) (c/u) (e*Y a b c u/Y a b c 1) := by
  refine ⟨merged_shrink ha hb hc he hu h.merged_nonneg,shifted_shrink ha hb hc he hu h.left_pos,?_⟩
  simpa only [y_swap a b c] using shifted_shrink ha hc hb he hu h.right_pos

abbrev Coordinates := Fin 6 → ℝ

def sides (z : Coordinates) : Fin 3 → ℝ := z ∘ (Fin.castAdd 3)

def sideSquare (z : Coordinates) (i : Fin 3) : ℝ := (sides z i)^2

def heightFloor (z : Coordinates) : ℝ :=
  size (sideSquare z 0) (sideSquare z 1) (sideSquare z 2) /
    (-discriminant (sideSquare z 0) (sideSquare z 1) (sideSquare z 2))

def middle (z : Coordinates) : ℝ := z 3*heightFloor z

def input (z : Coordinates) : Coordinates :=
  ![sideSquare z 0,sideSquare z 1,sideSquare z 2,z 4,middle z,z 5]

structure Cone (z : Coordinates) : Prop where
  triangle : PrincipalTriangleDomain.Triangle (sides z)
  ratio : 1 < z 3
  first : 0 < z 4
  last : 0 < z 5

structure Point (z : Coordinates) : Prop extends Cone z where
  admissible : Admissible (sideSquare z 0) (sideSquare z 1) (sideSquare z 2) (middle z)

def domain : Set Coordinates := {z | Point z}
abbrev Parameters := (domain : Set Coordinates)

private theorem square_pos {z : Coordinates} (h : Cone z) (i : Fin 3) : 0 < sideSquare z i :=
  sq_pos_of_pos (h.triangle i).1

private theorem discr_neg {z : Coordinates} (h : Cone z) :
    discriminant (sideSquare z 0) (sideSquare z 1) (sideSquare z 2) < 0 := by
  have ht := (PrincipalTriangleDomain.triangle_iff (sides z) (fun i => (h.triangle i).1)).mp h.triangle
  dsimp only [discriminant,sideSquare]
  unfold PrincipalTriangleDomain.discriminant at ht
  nlinarith only [ht]

private theorem floor_pos {z : Coordinates} (h : Cone z) : 0 < heightFloor z := by
  unfold heightFloor
  rw [size_eq]
  exact div_pos (y_pos (square_pos h 0) (square_pos h 1) (square_pos h 2) zero_lt_one) (neg_pos.mpr (discr_neg h))

private theorem middle_pos {z : Coordinates} (h : Cone z) : 0 < middle z :=
  mul_pos (zero_lt_one.trans h.ratio) (floor_pos h)

theorem input_pos (z : Parameters) (i : Fin 6) : 0 < input z.val i := by
  fin_cases i
  · exact square_pos z.property.toCone 0
  · exact square_pos z.property.toCone 1
  · exact square_pos z.property.toCone 2
  · exact z.property.first
  · exact middle_pos z.property.toCone
  · exact z.property.last

theorem leading_neg (z : Parameters) :
    leading (input z.val 0) (input z.val 1) (input z.val 2) (input z.val 4) < 0 := by
  let a := sideSquare z.val 0
  let b := sideSquare z.val 1
  let c := sideSquare z.val 2
  have hg : 0 < size a b c := by rw [size_eq]; exact y_pos (input_pos z 0) (input_pos z 1) (input_pos z 2) zero_lt_one
  have hd := discr_neg z.property.toCone
  have hp := z.property.ratio
  change leading a b c (middle z.val) < 0
  rw [show leading a b c (middle z.val) = (1-z.val 3)*size a b c by
    change size a b c+z.val 3*(size a b c/(-discriminant a b c))*discriminant a b c = _
    have hD : discriminant a b c ≠ 0 := hd.ne
    field_simp [hD]
    ring]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hp) hg

private def shrinkAt (z : Coordinates) (r : ℝ) : Coordinates :=
  ![r*z 0,r*z 1,r*z 2,z 3,z 4,z 5]

private theorem shrink_sides (z : Coordinates) (r : ℝ) (i : Fin 3) :
    sides (shrinkAt z r) i = r*sides z i := by fin_cases i <;> rfl

private theorem shrink_cone {z : Coordinates} (h : Cone z) {r : ℝ} (hr : 0 < r) : Cone (shrinkAt z r) := by
  refine ⟨?_,h.ratio,h.first,h.last⟩
  intro i
  simp_rw [shrink_sides,← Finset.mul_sum]
  exact ⟨mul_pos hr (h.triangle i).1,mul_lt_mul_of_pos_left (h.triangle i).2 hr⟩

private theorem shrink_point {z : Coordinates} (h : Point z) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    Point (shrinkAt z r) := by
  let u := 1/r^2
  let a := sideSquare z 0
  let b := sideSquare z 1
  let c := sideSquare z 2
  have hU : 1 ≤ u := by
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    simpa only [one_mul,one_pow] using (sq_le_sq₀ hr.le zero_le_one).mpr hr₁
  have hUp : 0 < u := zero_lt_one.trans_le hU
  have hq (i : Fin 3) : sideSquare (shrinkAt z r) i = sideSquare z i/u := by
    simp only [sideSquare,shrink_sides,u,div_div_eq_mul_div,div_one,mul_pow,mul_comm]
  have he : middle (shrinkAt z r) = middle z*Y a b c u/Y a b c 1 := by
    have hYp : 0 < Y a b c 1 := y_pos (square_pos h.toCone 0) (square_pos h.toCone 1) (square_pos h.toCone 2) zero_lt_one
    have hd : discriminant a b c < 0 := discr_neg h.toCone
    have hsum : size (a/u) (b/u) (c/u) = Y a b c u/u^2 := by
      unfold size Y
      field_simp [hUp.ne']
      ring
    have hdisc : discriminant (a/u) (b/u) (c/u) = discriminant a b c/u^2 := by
      simp only [discriminant]
      field_simp [hUp.ne']
    rw [middle,heightFloor,hq,hq,hq]
    change z 3*(size (a/u) (b/u) (c/u)/(-discriminant (a/u) (b/u) (c/u))) = _
    rw [hsum,hdisc]
    change _ = z 3*(size a b c/(-discriminant a b c))*Y a b c u/Y a b c 1
    rw [size_eq]
    field_simp [hUp.ne',hYp.ne',(neg_pos.mpr hd).ne']
  refine ⟨shrink_cone h.toCone hr,?_⟩
  rw [hq,hq,hq,he]
  exact admissible_shrink (square_pos h.toCone 0) (square_pos h.toCone 1) (square_pos h.toCone 2)
    (middle_pos h.toCone) hU h.admissible

private def small : Set Coordinates := {z | Cone z ∧ ∀ i : Fin 3, sides z i < 1/2}

private theorem small_convex : Convex ℝ small := by
  apply convex_iff_forall_pos.mpr
  intro x hx y hy a b ha hb hab
  have hL (i : Fin 3) : sides (a • x+b • y) i = a*sides x i+b*sides y i := rfl
  have hsmall (u v : ℝ) (hu : u < 1/2) (hv : v < 1/2) : a*u+b*v < 1/2 := by
    linarith only [mul_lt_mul_of_pos_left hu ha,mul_lt_mul_of_pos_left hv hb,hab]
  refine ⟨⟨?_,?_,?_,?_⟩,fun i => hL i ▸ hsmall _ _ (hx.2 i) (hy.2 i)⟩
  · intro i
    simp_rw [hL,Finset.sum_add_distrib,← Finset.mul_sum]
    exact ⟨add_pos (mul_pos ha (hx.1.triangle i).1) (mul_pos hb (hy.1.triangle i).1),
      add_lt_add (mul_lt_mul_of_pos_left (hx.1.triangle i).2 ha) (mul_lt_mul_of_pos_left (hy.1.triangle i).2 hb)⟩
  · change 1 < a*x 3+b*y 3
    linarith only [mul_lt_mul_of_pos_left hx.1.ratio ha,mul_lt_mul_of_pos_left hy.1.ratio hb,hab]
  · exact add_pos (mul_pos ha hx.1.first) (mul_pos hb hy.1.first)
  · exact add_pos (mul_pos ha hx.1.last) (mul_pos hb hy.1.last)

private theorem small_subset : small ⊆ domain := by
  intro z hz
  have hlt (i : Fin 3) : sideSquare z i < 1/4 := by
    simpa only [sideSquare,show (1/2 : ℝ)^2 = 1/4 by norm_num] using
      (sq_lt_sq₀ (hz.1.triangle i).1.le (by norm_num)).mpr (hz.2 i)
  have hbnd (i j k : Fin 3) : sideSquare z i*(sideSquare z j+sideSquare z k) < 1 := by
    have hs : sideSquare z j+sideSquare z k < 1/2 := by linarith only [hlt j,hlt k]
    calc
      _ ≤ (1/4)*(1/2) := mul_le_mul (hlt i).le hs.le (add_nonneg (square_pos hz.1 j).le (square_pos hz.1 k).le) (by norm_num)
      _ < _ := by norm_num
  have hA := square_pos hz.1 0
  have hB := square_pos hz.1 1
  have hC := square_pos hz.1 2
  have hE := middle_pos hz.1
  refine ⟨hz.1,⟨?_,?_,?_⟩⟩
  · unfold merged
    nlinarith only [hB,hC,mul_pos hE (sub_pos.mpr (hbnd 0 1 2))]
  · unfold shifted
    exact add_pos (mul_pos (add_pos zero_lt_one hB) (add_pos (add_pos zero_lt_one hC) hA))
      (mul_pos hE (sub_pos.mpr (hbnd 1 2 0)))
  · unfold shifted
    exact add_pos (mul_pos (add_pos zero_lt_one hC) (add_pos (add_pos zero_lt_one hB) hA))
      (mul_pos hE (sub_pos.mpr (hbnd 2 1 0)))

private theorem reaches_small (z : Coordinates) (hz : z ∈ domain) : ∃ w ∈ small, JoinedIn domain z w := by
  let r := 1/(1+4*(z 0+z 1+z 2))
  have hp (i : Fin 3) : 0 < sides z i := (hz.triangle i).1
  have h₀ : 0 < z 0 := hp 0
  have h₁ : 0 < z 1 := hp 1
  have h₂ : 0 < z 2 := hp 2
  have hDen : 0 < 1+4*(z 0+z 1+z 2) := by positivity
  have hr : 0 < r := div_pos zero_lt_one hDen
  have hr₁ : r ≤ 1 := (div_le_one hDen).mpr (by linarith only [h₀,h₁,h₂])
  have hl (i : Fin 3) : r*sides z i < 1/2 := by
    dsimp only [r]
    rw [div_mul_eq_mul_div,one_mul]
    apply (div_lt_iff₀ hDen).mpr
    fin_cases i <;> change _ < (1/2)*(1+4*(z 0+z 1+z 2)) <;>
      first
      | change z 0 < _; linarith only [h₀,h₁,h₂]
      | change z 1 < _; linarith only [h₀,h₁,h₂]
      | change z 2 < _; linarith only [h₀,h₁,h₂]
  refine ⟨shrinkAt z r,⟨shrink_cone hz.toCone hr,fun i => (shrink_sides z r i).trans_lt (hl i)⟩,?_⟩
  apply JoinedIn.ofLine (f := fun t : ℝ => shrinkAt z (1+t*(r-1)))
  · apply Continuous.continuousOn
    apply continuous_pi
    intro i
    have ht : Continuous (fun t : ℝ => 1+t*(r-1)) := continuous_const.add (continuous_id.mul continuous_const)
    fin_cases i
    · exact ht.mul continuous_const
    · exact ht.mul continuous_const
    · exact ht.mul continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  · funext i
    fin_cases i <;> simp [shrinkAt]
  · have ht : 1+(1:ℝ)*(r-1) = r := by ring
    rw [ht]
  rintro _ ⟨t,ht,rfl⟩
  have ht₀ : 0 ≤ t := ht.1
  have ht₁ : t ≤ 1 := ht.2
  have hpos : 0 < 1+t*(r-1) := by nlinarith only [hr,mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr hr₁)]
  have hle : 1+t*(r-1) ≤ 1 := by nlinarith only [mul_nonpos_of_nonneg_of_nonpos ht₀ (sub_nonpos.mpr hr₁)]
  exact shrink_point hz hpos hle

private theorem small_nonempty : small.Nonempty := by
  let z : Coordinates := ![1/4,1/4,1/4,2,1,1]
  have h : sides z = fun _ => (1/4 : ℝ) := by
    funext i
    fin_cases i <;> rfl
  refine ⟨z,⟨?_,by change (1:ℝ)<2; norm_num,by exact zero_lt_one,by exact zero_lt_one⟩,?_⟩
  · intro i
    rw [h]
    have hg := PrincipalTriangleDomain.sum_complement (fun _ => (1/4 : ℝ)) i
    have he : (∑ _j ∈ Finset.univ.erase i, (1/4 : ℝ)) = 1/2 := by linarith only [hg]
    rw [he]
    norm_num
  · intro i
    rw [h]
    norm_num

theorem pathConnected : IsPathConnected domain := by
  obtain ⟨w,hw⟩ := small_nonempty
  refine ⟨w,small_subset hw,?_⟩
  intro z hz
  obtain ⟨v,hv,hZv⟩ := reaches_small z hz
  exact (((small_convex.isPathConnected small_nonempty).joinedIn w hw v hv).mono small_subset).trans hZv.symm

instance : PreconnectedSpace Parameters := isPreconnected_iff_preconnectedSpace.mp pathConnected.isConnected.isPreconnected

theorem continuous_input : Continuous (fun z : Parameters => input z.val) := by
  have hi (i : Fin 6) : Continuous (fun z : Parameters => z.val i) := (continuous_apply i).comp continuous_subtype_val
  have hq (i : Fin 3) : Continuous (fun z : Parameters => sideSquare z.val i) := (hi (i.castAdd 3)).pow 2
  have hS : Continuous (fun z : Parameters => size (sideSquare z.val 0) (sideSquare z.val 1) (sideSquare z.val 2)) := by
    unfold size
    fun_prop
  have hH : Continuous (fun z : Parameters => discriminant (sideSquare z.val 0) (sideSquare z.val 1) (sideSquare z.val 2)) := by
    unfold discriminant
    fun_prop
  have hE : Continuous (fun z : Parameters => middle z.val) :=
    (hi 3).mul (hS.div hH.neg (fun z => (neg_pos.mpr (discr_neg z.property.toCone)).ne'))
  apply continuous_pi
  intro i
  fin_cases i
  · exact hq 0
  · exact hq 1
  · exact hq 2
  · exact hi 4
  · exact hE
  · exact hi 5

theorem present (x : Coordinates) (hx : ∀ i, 0 < x i) (hB : Admissible (x 0) (x 1) (x 2) (x 4))
    (hL : leading (x 0) (x 1) (x 2) (x 4) < 0) : ∃ z : Parameters, input z.val = x := by
  let Q := size (x 0) (x 1) (x 2)
  let L := discriminant (x 0) (x 1) (x 2)
  have hQ : 0 < Q := by dsimp only [Q]; rw [size_eq]; exact y_pos (hx 0) (hx 1) (hx 2) zero_lt_one
  have hL' : Q+x 4*L < 0 := hL
  have hD : L < 0 := by
    by_contra! hh
    exact (add_pos_of_pos_of_nonneg hQ (mul_nonneg (hx 4).le hh)).not_gt hL'
  have hDpos : 0 < -L := neg_pos.mpr hD
  let floor := Q/(-L)
  have hFloor : 0 < floor := div_pos hQ hDpos
  let z : Coordinates := ![Real.sqrt (x 0),Real.sqrt (x 1),Real.sqrt (x 2),x 4/floor,x 3,x 5]
  have hSq (i : Fin 3) : sideSquare z i = x (i.castAdd 3) := by
    fin_cases i
    · exact Real.sq_sqrt (hx 0).le
    · exact Real.sq_sqrt (hx 1).le
    · exact Real.sq_sqrt (hx 2).le
  have hSides (i : Fin 3) : 0 < sides z i := by
    fin_cases i
    · exact Real.sqrt_pos.mpr (hx 0)
    · exact Real.sqrt_pos.mpr (hx 1)
    · exact Real.sqrt_pos.mpr (hx 2)
  have hDisc : PrincipalTriangleDomain.discriminant (sides z 0) (sides z 1) (sides z 2) = L := by
    have he : PrincipalTriangleDomain.discriminant (sides z 0) (sides z 1) (sides z 2) =
        discriminant (sideSquare z 0) (sideSquare z 1) (sideSquare z 2) := by
      unfold PrincipalTriangleDomain.discriminant discriminant sideSquare
      ring
    rw [he,hSq,hSq,hSq]
    rfl
  have hT : PrincipalTriangleDomain.Triangle (sides z) :=
    (PrincipalTriangleDomain.triangle_iff _ hSides).mpr (hDisc.symm ▸ hD)
  have hFloorZ : heightFloor z = floor := by
    unfold heightFloor
    rw [hSq,hSq,hSq]
    rfl
  have hE : middle z = x 4 := by
    rw [middle,hFloorZ]
    change (x 4/floor)*floor = x 4
    exact div_mul_cancel₀ _ hFloor.ne'
  have hRatio : 1 < z 3 := by
    change 1 < x 4/floor
    apply (lt_div_iff₀ hFloor).mpr
    rw [one_mul]
    apply (div_lt_iff₀ hDpos).mpr
    nlinarith only [hL']
  have hz : z ∈ domain := by
    refine ⟨⟨hT,hRatio,hx 3,hx 5⟩,?_⟩
    rw [hSq,hSq,hSq,hE]
    exact hB
  refine ⟨⟨z,hz⟩,?_⟩
  funext i
  fin_cases i
  · exact hSq 0
  · exact hSq 1
  · exact hSq 2
  · rfl
  · exact hE
  · rfl

end

end OMA.MDO4.SixChamberTriangleDomain
