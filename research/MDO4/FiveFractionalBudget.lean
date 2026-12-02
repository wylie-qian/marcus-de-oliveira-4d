import MDO4.FiveChamberCosts

/-! Fractional crossed-pair costs for the five-axis two-singleton section. -/

namespace OMA.MDO4.FiveFractionalBudget

open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open CanonicalMatrixBudget (canonicalObstruction unitary_dcf)
open CanonicalCrossedBudget (unitary_dcf_other_singleton)

noncomputable section

private abbrev cost (U : Unitary4) := ordinaryCost (weight U)

private abbrev limit (U : Unitary4) := -expectation (weight U) exceptional

/-- Left singleton, right singleton, or their sum. -/
def singletonTotal {R : Type*} [CommRing R] (g : Fin 3) (b c : R) : R :=
  if g = 0 then b else if g = 1 then c else b+c

@[simp] theorem singletonTotal_zero {R : Type*} [CommRing R] (b c : R) :
    singletonTotal 0 b c = b := rfl

@[simp] theorem singletonTotal_one {R : Type*} [CommRing R] (b c : R) :
    singletonTotal 1 b c = c := rfl

@[simp] theorem singletonTotal_two {R : Type*} [CommRing R] (b c : R) :
    singletonTotal 2 b c = b+c := rfl

def spectralDff {R : Type*} [CommRing R] (a d e : R) : R :=
  1+a+(1+a+a^2)*(d+e)+(1+a-2*a^2)*d*e

private theorem spectralDff_pos (U : Unitary4) {a d e : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : a*cost U 0+d*cost U 9+e*cost U 10 < limit U) : 0 < spectralDff a d e := by
  have hf := ThreeAxisPositivity.mixedFactor_pos U 6 a d e ha hd he h
  change 0 < (a*a+a+1)*(d+e)+a+1-(2*a*a-a-1)*d*e at hf
  unfold spectralDff
  nlinarith only [hf]

private theorem singletonTotal_nonneg (g : Fin 3) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ singletonTotal g b c := by
  fin_cases g
  · exact hb
  · exact hc
  · exact add_nonneg hb hc

private theorem singleton_witness (U : Unitary4) (g : Fin 3) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ Y : ℝ, 0 ≤ Y ∧
      canonicalObstruction (weight U) ≤ Real.sqrt (cost U 0)*(Y+Real.sqrt (cost U 9)) ∧
      singletonTotal g b c*Y^2 ≤ b*cost U 3+c*cost U 4 := by
  have h3 := Real.sq_sqrt (ordinaryCost_nonneg U 3)
  have h4 := Real.sq_sqrt (ordinaryCost_nonneg U 4)
  fin_cases g
  · refine ⟨Real.sqrt (cost U 3), Real.sqrt_nonneg _, unitary_dcf U, ?_⟩
    change b*(Real.sqrt (cost U 3))^2 ≤ _
    rw [h3]
    exact le_add_of_nonneg_right (mul_nonneg hc (ordinaryCost_nonneg U 4))
  · refine ⟨Real.sqrt (cost U 4), Real.sqrt_nonneg _, unitary_dcf_other_singleton U, ?_⟩
    change c*(Real.sqrt (cost U 4))^2 ≤ _
    rw [h4]
    exact le_add_of_nonneg_left (mul_nonneg hb (ordinaryCost_nonneg U 3))
  · rcases le_total (cost U 3) (cost U 4) with hh | hh
    · refine ⟨Real.sqrt (cost U 3), Real.sqrt_nonneg _, unitary_dcf U, ?_⟩
      change (b+c)*(Real.sqrt (cost U 3))^2 ≤ _
      rw [h3]
      nlinarith only [mul_le_mul_of_nonneg_left hh hc]
    · refine ⟨Real.sqrt (cost U 4), Real.sqrt_nonneg _, unitary_dcf_other_singleton U, ?_⟩
      change (b+c)*(Real.sqrt (cost U 4))^2 ≤ _
      rw [h4]
      nlinarith only [mul_le_mul_of_nonneg_left hh hb]

private theorem reserve (U : Unitary4) {a s d e Y : ℝ} {θ : ℝ}
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hd : 0 ≤ d) (he : 0 ≤ e) (hY : 0 ≤ Y)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hV : 0 < s+θ*d)
    (hroot : canonicalObstruction (weight U) ≤ Real.sqrt (cost U 0)*(Y+Real.sqrt (cost U 9)))
    (h : a*cost U 0+s*Y^2+d*cost U 9+e*cost U 10 < limit U) :
    let u := 1-a*(s*(θ*d)/(s+θ*d))
    0 < u ∧ a*cost U 0+((1-θ)*d/u)*cost U 9+(e/u)*cost U 10 < limit U := by
  let τ := canonicalObstruction (weight U)
  let A := Real.sqrt (cost U 0)
  let F := Real.sqrt (cost U 9)
  let G := Real.sqrt (cost U 10)
  have hA := Real.sqrt_nonneg (cost U 0)
  have hF := Real.sqrt_nonneg (cost U 9)
  have hm₀ : A^2 = cost U 0 := Real.sq_sqrt (ordinaryCost_nonneg U 0)
  have hm₁ : F^2 = cost U 9 := Real.sq_sqrt (ordinaryCost_nonneg U 9)
  have hm₂ : G^2 = cost U 10 := Real.sq_sqrt (ordinaryCost_nonneg U 10)
  have hcost : a*A^2+s*Y^2+d*F^2+e*G^2 < 2*τ := by
    rw [hm₀,hm₁,hm₂]
    dsimp only [τ, canonicalObstruction]
    linarith only [h]
  have hτ : 0 < τ := by
    have hn : 0 ≤ a*A^2+s*Y^2+d*F^2+e*G^2 := by positivity
    linarith only [hcost,hn]
  have hA' : 0 < A := by
    rcases (show 0 ≤ A from hA).eq_or_lt with hz | hz
    · have hr : τ ≤ A*(Y+F) := hroot
      rw [← hz, zero_mul] at hr
      linarith only [hτ,hr]
    · exact hz
  let paid := s*(θ*d)/(s+θ*d)
  let R := s*Y^2+(θ*d)*F^2
  let S := ((1-θ)*d)*F^2+e*G^2
  have hpaid : 0 ≤ paid := div_nonneg (mul_nonneg hs (mul_nonneg hθ hd)) hV.le
  have hreserve : paid*τ^2 ≤ A^2*R :=
    SpectralOrbit.harmonic_root_budget hτ.le hA hY hF hs (mul_nonneg hθ hd) hV hroot
  have hθc : 0 ≤ 1-θ := sub_nonneg.mpr hθ1
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hsum : a*A^2+R+S < 2*τ := by dsimp only [R,S]; linarith only [hcost]
  obtain ⟨hu,hpart⟩ := SpectralOrbit.compress_by_mass_bound (sq_pos_of_pos hA')
    ha hpaid hS hreserve hsum
  let u := 1-a*paid
  have heq : (((1-θ)*d)/u)*cost U 9+(e/u)*cost U 10 = S/u := by
    rw [← hm₁, ← hm₂]
    dsimp only [S]
    ring
  have hfinal : a*cost U 0+(((1-θ)*d)/u)*cost U 9+(e/u)*cost U 10 < limit U := by
    rw [add_assoc, heq, ← hm₀]
    dsimp only [τ, canonicalObstruction] at hpart
    linarith only [hpart]
  exact ⟨hu,hfinal⟩

private theorem collapsed (U : Unitary4) (g : Fin 3) {a b c d e : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a*cost U 0+b*cost U 3+c*cost U 4+d*cost U 9+e*cost U 10 < limit U) :
    ∃ Y : ℝ, 0 ≤ Y ∧
      canonicalObstruction (weight U) ≤ Real.sqrt (cost U 0)*(Y+Real.sqrt (cost U 9)) ∧
      a*cost U 0+singletonTotal g b c*Y^2+d*cost U 9+e*cost U 10 < limit U := by
  obtain ⟨Y,hY,hroot,hbound⟩ := singleton_witness U g hb hc
  exact ⟨Y,hY,hroot,by linarith only [h,hbound]⟩

theorem merged_nonneg (U : Unitary4) (g : Fin 3) {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : a*cost U 0+b*cost U 3+c*cost U 4+d*cost U 9+e*cost U 10 < limit U) :
    0 ≤ FiveChamberCosts.joint a (singletonTotal g b c) d := by
  let s := singletonTotal g b c
  have hs : 0 ≤ s := singletonTotal_nonneg g hb hc
  by_cases hV : 0 < s+d
  · obtain ⟨Y,hY,hroot,hcost⟩ := collapsed U g hb hc h
    obtain ⟨hu,_⟩ := reserve U ha hs hd he hY (θ := 1) (by norm_num) (le_refl 1)
      (by simpa using hV) hroot hcost
    simp only [one_mul] at hu
    have hr : (s+d)*(1-a*(s*d/(s+d))) = FiveChamberCosts.joint a s d := by
      unfold FiveChamberCosts.joint
      field_simp [hV.ne']
    rw [← hr]
    exact (mul_pos hV hu).le
  · have hs0 : s = 0 := by linarith only [hs,hd,hV]
    have hd0 : d = 0 := by linarith only [hs,hd,hV]
    change 0 ≤ FiveChamberCosts.joint a s d
    simp [FiveChamberCosts.joint,hs0,hd0]

def cleared {R : Type*} [CommRing R] (spectral : Bool) (a d e n k V W : R) : R :=
  let mid := if spectral then 1+a+a^2 else 1
  let low := if spectral then 1+a-2*a^2 else 1-a
  k*(1+a)*W^2+mid*((k-n)*d+k*e)*V*W+(k-n)*low*d*e*V^2

/-- The DFF cost or spectral factor on the compressed budget, with its
positive denominator removed. -/
def fractional {R : Type*} [CommRing R] (spectral : Bool) (a s d e n k : R) : R :=
  let V := k*s+n*d
  let W := V-n*a*s*d
  cleared spectral a d e n k V W

theorem fractional_nonneg (U : Unitary4) (g : Fin 3) (spectral : Bool)
    {a b c d e n k : ℝ} (hn : 0 < n) (hnk : n < k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : a*cost U 0+b*cost U 3+c*cost U 4+d*cost U 9+e*cost U 10 < limit U) :
    0 ≤ fractional spectral a (singletonTotal g b c) d e n k := by
  let s := singletonTotal g b c
  let V := k*s+n*d
  let W := V-n*a*s*d
  let θ := n/k
  have hk : 0 < k := hn.trans hnk
  have hs : 0 ≤ s := singletonTotal_nonneg g hb hc
  have hV₀ : 0 ≤ V := add_nonneg (mul_nonneg hk.le hs) (mul_nonneg hn.le hd)
  rcases hV₀.eq_or_lt with hV | hV
  · have h0 : k*s+n*d = 0 := hV.symm
    have hks : k*s=0 := by linarith only [h0,mul_nonneg hk.le hs,mul_nonneg hn.le hd]
    have hnd : n*d=0 := by linarith only [h0,mul_nonneg hk.le hs,mul_nonneg hn.le hd]
    have hs0 := (mul_eq_zero.mp hks).resolve_left hk.ne'
    have hd0 := (mul_eq_zero.mp hnd).resolve_left hn.ne'
    change 0 ≤ fractional spectral a s d e n k
    simp [fractional, cleared, hs0, hd0]
  have hθ : 0 < θ := div_pos hn hk
  have hθ1 : θ < 1 := (div_lt_one hk).2 hnk
  have hv : s+θ*d = V/k := by dsimp only [θ,V]; field_simp [hk.ne']
  have hv' : 0 < s+θ*d := hv.symm ▸ div_pos hV hk
  obtain ⟨Y,hY,hroot,hcost⟩ := collapsed U g hb hc h
  obtain ⟨hu,hproject⟩ := reserve U ha hs hd he hY hθ.le hθ1.le hv' hroot hcost
  let u := 1-a*(s*(θ*d)/(s+θ*d))
  let D := ((1-θ)*d)/u
  let E := e/u
  have hu' : 0 < u := hu
  have hD : 0 ≤ D := div_nonneg (mul_nonneg (sub_nonneg.mpr hθ1.le) hd) hu.le
  have hE : 0 ≤ E := div_nonneg he hu.le
  have hW : W = u*V := by
    dsimp only [W,u,θ]
    rw [show s+n/k*d = V/k from hv]
    field_simp [hk.ne',hV.ne']
  have hW' : 0 < W := hW.symm ▸ mul_pos hu' hV
  have hp : 0 < if spectral then spectralDff a D E else FiveChamberCosts.crossed a D E := by
    cases spectral
    · exact FiveChamberCosts.dff_pos U ha hD hE hproject
    · exact spectralDff_pos U ha hD hE hproject
  have hid : fractional spectral a s d e n k =
      k*W^2*(if spectral then spectralDff a D E else FiveChamberCosts.crossed a D E) := by
    change cleared spectral a d e n k V W = _
    rw [hW]
    cases spectral <;>
      simp only [cleared, spectralDff, FiveChamberCosts.crossed, Bool.false_eq_true,
        if_false, if_true, D,E,θ]
    all_goals field_simp [hu'.ne',hk.ne']
    all_goals ring
  rw [hid]
  exact (mul_pos (mul_pos hk (sq_pos_of_pos hW')) hp).le

theorem shifted_pos (U : Unitary4) {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : a*cost U 0+b*cost U 3+c*cost U 4+d*cost U 9+e*cost U 10 < limit U) :
    0 < FiveChamberCosts.crossed d b (c+a) ∧ 0 < FiveChamberCosts.crossed d c (b+a) := by
  apply CanonicalCrossedBudget.unitary_shifted_ccf U a b c d ha hb hc hd
  unfold canonicalObstruction
  linarith only [h,mul_nonneg he (ordinaryCost_nonneg U 10)]

end

end OMA.MDO4.FiveFractionalBudget
