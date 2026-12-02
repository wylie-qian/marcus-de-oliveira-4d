import MDO4.SixChamberMergedCosts

/-! Shifted and disjoint harmonic costs on the six-axis singleton block support. -/

namespace OMA.MDO4.SixDisjointCosts

open SpectralOrbit (Unitary4)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open CanonicalMatrixBudget (canonicalObstruction unitary_dcf)
open CanonicalCrossedBudget (unitary_dff unitary_dcf_other_singleton)
open FiveFractionalBudget (singletonTotal singletonTotal_zero singletonTotal_one singletonTotal_two spectralDff)
open FiveChamberCosts (crossed)

noncomputable section

private abbrev cost (U : Unitary4) := ordinaryCost (weight U)
private abbrev limit (U : Unitary4) := -expectation (weight U) exceptional

private theorem group_nonneg (g : Fin 3) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ singletonTotal g b c := by
  fin_cases g
  · exact hb
  · exact hc
  · exact add_nonneg hb hc

private theorem singleton_root (U : Unitary4) (g : Fin 3) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ Y : ℝ, 0 ≤ Y ∧ canonicalObstruction (weight U) ≤ Real.sqrt (cost U 0)*(Y+Real.sqrt (cost U 9)) ∧
      singletonTotal g b c*Y^2 ≤ b*cost U 3+c*cost U 4 := by
  fin_cases g
  · refine ⟨Real.sqrt (cost U 3), Real.sqrt_nonneg _, unitary_dcf U, ?_⟩
    change singletonTotal 0 b c * _ ≤ _
    rw [singletonTotal_zero, Real.sq_sqrt (ordinaryCost_nonneg U 3)]
    exact le_add_of_nonneg_right (mul_nonneg hc (ordinaryCost_nonneg U 4))
  · refine ⟨Real.sqrt (cost U 4), Real.sqrt_nonneg _, unitary_dcf_other_singleton U, ?_⟩
    change singletonTotal 1 b c * _ ≤ _
    rw [singletonTotal_one, Real.sq_sqrt (ordinaryCost_nonneg U 4)]
    exact le_add_of_nonneg_left (mul_nonneg hb (ordinaryCost_nonneg U 3))
  · rcases le_total (cost U 3) (cost U 4) with h | h
    · refine ⟨Real.sqrt (cost U 3), Real.sqrt_nonneg _, unitary_dcf U, ?_⟩
      change singletonTotal 2 b c * _ ≤ _
      rw [singletonTotal_two, Real.sq_sqrt (ordinaryCost_nonneg U 3)]
      nlinarith only [mul_le_mul_of_nonneg_left h hc]
    · refine ⟨Real.sqrt (cost U 4), Real.sqrt_nonneg _, unitary_dcf_other_singleton U, ?_⟩
      change singletonTotal 2 b c * _ ≤ _
      rw [singletonTotal_two, Real.sq_sqrt (ordinaryCost_nonneg U 4)]
      nlinarith only [mul_le_mul_of_nonneg_left h hb]

private theorem dcf_third (U : Unitary4) :
    canonicalObstruction (weight U) ≤ Real.sqrt (cost U 0)*(Real.sqrt (cost U 5)+Real.sqrt (cost U 10)) := by
  let V := BudgetSymmetry.stabilizerUnitary 16 U
  have h := unitary_dcf V
  dsimp only [V, canonicalObstruction] at *
  simpa only [BudgetSymmetry.exceptional_stabilizer, BudgetSymmetry.ordinaryCost_stabilizer,
    show ContactOrbitData.axis 16 0 = 0 by decide +kernel,
    show ContactOrbitData.axis 16 3 = 5 by decide +kernel,
    show ContactOrbitData.axis 16 9 = 10 by decide +kernel] using h

/-- The spectral crossed-pair factor follows from the ordinary crossed-pair
polynomial for any nonnegative scalar coefficients. -/
theorem spectral_pos_of_crossed {a d e : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hbudget : 0 < crossed a d e) : 0 < spectralDff a d e := by
  unfold crossed at hbudget
  unfold spectralDff
  by_cases h₁ : a ≤ 1
  · have hd' : 0 ≤ 1+a-2*a^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 2*a+1 by positivity)]
    positivity
  let L := 2*(a+1)-(a-1)*(d+e)
  by_cases hL : 0 < L
  · have hq : 0 ≤ 2*a^2-a-1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h₁)))
        (show 0 ≤ 2*a+1 by positivity)]
    have hp := mul_pos hL (show 0 < (2*a+1)*(d+e)+2 by positivity)
    dsimp only [L] at hp
    nlinarith only [hp,mul_nonneg hq (sq_nonneg (d-e))]
  · have hp := mul_pos (show 0 < 2*a+1 by positivity) hbudget
    have hn := mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt hL)
    dsimp only [L] at hn
    nlinarith only [hp,hn]

def shiftedFactor {R : Type*} [CommRing R] (spectral : Bool) (a d e : R) : R :=
  if spectral then spectralDff a d e else crossed a d e

/-- A compatible singleton cost can be moved to the other crossed pair. -/
theorem shifted_pos (U : Unitary4) (g : Fin 3) (spectral : Bool) {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hcost : a*cost U 0+b*cost U 3+c*cost U 4+d*cost U 5+e*cost U 9+f*cost U 10 < limit U) :
    0 < shiftedFactor spectral a e (f+singletonTotal g b c) := by
  let A := Real.sqrt (cost U 0)
  let F := Real.sqrt (cost U 9)
  let G := Real.sqrt (cost U 10)
  let τ := canonicalObstruction (weight U)
  let s := singletonTotal g b c
  have hs := group_nonneg g hb hc
  obtain ⟨Y,hY,hroot,hYcost⟩ := singleton_root U g hb hc
  let T := min G Y
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hT : 0 ≤ T := le_min hG hY
  have hsA : A^2 = cost U 0 := Real.sq_sqrt (ordinaryCost_nonneg U 0)
  have hsF : F^2 = cost U 9 := Real.sq_sqrt (ordinaryCost_nonneg U 9)
  have hsG : G^2 = cost U 10 := Real.sq_sqrt (ordinaryCost_nonneg U 10)
  have hmatrix : 2*τ ≤ A^2+2*A*(F+T)+2*F*T := by
    rcases le_total G Y with hh | hh
    · rw [show T = G from min_eq_left hh, hsA]
      exact unitary_dff U
    · rw [show T = Y from min_eq_right hh]
      change τ ≤ A*(Y+F) at hroot
      nlinarith only [hroot,sq_nonneg A,mul_nonneg hF hY]
  have hfclip : f*T^2 ≤ f*cost U 10 := by
    rw [← hsG]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ hT hG).2 (min_le_left _ _)) hf
  have hsclip : s*T^2 ≤ b*cost U 3+c*cost U 4 :=
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hT hY).2 (min_le_right _ _)) hs).trans hYcost
  have hclip : a*A^2+e*F^2+(f+s)*T^2 < 2*τ := by
    rw [hsA,hsF]
    dsimp only [τ,canonicalObstruction]
    nlinarith only [hcost,hfclip,hsclip,mul_nonneg hd (ordinaryCost_nonneg U 5)]
  have hp : 0 < crossed a e (f+s) := SpectralOrbit.crossed_pair_cost_pos ha he (add_nonneg hf hs) hmatrix hclip
  cases spectral
  · exact hp
  · exact spectral_pos_of_crossed ha he (add_nonneg hf hs) hp

def disjointFactor {R : Type*} [CommRing R] (a s t e f n k : R) : R :=
  let V := k*s+n*e
  let W := k*t+n*f
  V*W-n*a*(s*e*W+t*f*V)

private theorem weighted_eq_zero {k n x y : ℝ} (hk : 0 < k) (hn : 0 < n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ¬0 < k*x+n*y) : x = 0 ∧ y = 0 := by
  have h₁ : k*x=0 := by linarith only [mul_nonneg hk.le hx,mul_nonneg hn.le hy,le_of_not_gt h]
  have h₂ : n*y=0 := by linarith only [mul_nonneg hk.le hx,mul_nonneg hn.le hy,le_of_not_gt h]
  exact ⟨(mul_eq_zero.mp h₁).resolve_left hk.ne', (mul_eq_zero.mp h₂).resolve_left hn.ne'⟩

/-- The sum of the two disjoint harmonic costs gives a cleared nonnegative slack. -/
theorem disjoint_nonneg (U : Unitary4) {a b c d e f n k : ℝ} (hn : 0 < n) (hnk : n ≤ k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hcost : a*cost U 0+b*cost U 3+c*cost U 4+d*cost U 5+e*cost U 9+f*cost U 10 < limit U) :
    0 ≤ disjointFactor a (b+c) d e f n k := by
  let s := b+c
  let V := k*s+n*e
  let W := k*d+n*f
  have hs : 0 ≤ s := add_nonneg hb hc
  have hk : 0 < k := hn.trans_le hnk
  by_cases hV : 0 < V
  swap
  · obtain ⟨hS,hE⟩ := weighted_eq_zero (x := s) hk hn hs he hV
    change 0 ≤ disjointFactor a s d e f n k
    simp [disjointFactor,hS,hE]
  by_cases hW : 0 < W
  swap
  · obtain ⟨hD,hF⟩ := weighted_eq_zero hk hn hd hf hW
    change 0 ≤ disjointFactor a s d e f n k
    simp [disjointFactor,hD,hF]
  let θ := n/k
  have hθ : 0 ≤ θ := div_nonneg hn.le hk.le
  have hθ₁ : θ ≤ 1 := (div_le_one hk).2 hnk
  have hVE : s+θ*e = V/k := by dsimp only [θ,V]; field_simp [hk.ne']
  have hWF : d+θ*f = W/k := by dsimp only [θ,W]; field_simp [hk.ne']
  have hVE' : 0 < s+θ*e := hVE.symm ▸ div_pos hV hk
  have hWF' : 0 < d+θ*f := hWF.symm ▸ div_pos hW hk
  let A := Real.sqrt (cost U 0)
  let F := Real.sqrt (cost U 9)
  let G := Real.sqrt (cost U 10)
  let Z := Real.sqrt (cost U 5)
  let τ := canonicalObstruction (weight U)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hZ : 0 ≤ Z := Real.sqrt_nonneg _
  obtain ⟨Y,hY,hroot,hYcost⟩ := singleton_root U 2 hb hc
  simp only [singletonTotal_two] at hYcost
  change τ ≤ A*(Y+F) at hroot
  have hroot' : τ ≤ A*(Z+G) := dcf_third U
  let R := s*Y^2+(θ*e)*F^2+d*Z^2+(θ*f)*G^2
  have hθe : θ*e ≤ e := mul_le_of_le_one_left he hθ₁
  have hθf : θ*f ≤ f := mul_le_of_le_one_left hf hθ₁
  have h : a*A^2+R < 2*τ := by
    dsimp only [A,F,G,Z,τ,R,canonicalObstruction]
    rw [Real.sq_sqrt (ordinaryCost_nonneg U 0), Real.sq_sqrt (ordinaryCost_nonneg U 9),
      Real.sq_sqrt (ordinaryCost_nonneg U 5), Real.sq_sqrt (ordinaryCost_nonneg U 10)]
    nlinarith only [hcost,hYcost,
      mul_le_mul_of_nonneg_right hθe (ordinaryCost_nonneg U 9),
      mul_le_mul_of_nonneg_right hθf (ordinaryCost_nonneg U 10)]
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hτ : 0 < τ := by linarith only [h,hR,mul_nonneg ha (sq_nonneg A)]
  have hA' : 0 < A := by
    rcases hA.eq_or_lt with heq | hp
    · rw [← heq,zero_mul] at hroot
      linarith only [hroot,hτ]
    · exact hp
  let paid := s*(θ*e)/(s+θ*e)+d*(θ*f)/(d+θ*f)
  have hp₁ := SpectralOrbit.harmonic_root_budget hτ.le hA hY hF hs (mul_nonneg hθ he) hVE' hroot
  have hp₂ := SpectralOrbit.harmonic_root_budget hτ.le hA hZ hG hd (mul_nonneg hθ hf) hWF' hroot'
  have hpaid : 0 ≤ paid := add_nonneg (div_nonneg (mul_nonneg hs (mul_nonneg hθ he)) hVE'.le)
    (div_nonneg (mul_nonneg hd (mul_nonneg hθ hf)) hWF'.le)
  have hh : paid*τ^2 ≤ A^2*R := by dsimp only [paid,R]; nlinarith only [hp₁,hp₂]
  have hu : 0 < 1-a*paid := (SpectralOrbit.compress_by_mass_bound (sq_pos_of_pos hA')
    ha hpaid (le_refl 0) hh (by simpa using h)).1
  have hid : V*W*(1-a*paid) = disjointFactor a s d e f n k := by
    change V*W*(1-a*paid) = V*W-n*a*(s*e*W+d*f*V)
    dsimp only [paid]
    rw [hVE,hWF]
    dsimp only [θ]
    field_simp [hV.ne',hW.ne',hk.ne']
  rw [← hid]
  exact (mul_pos (mul_pos hV hW) hu).le

end

end OMA.MDO4.SixDisjointCosts
