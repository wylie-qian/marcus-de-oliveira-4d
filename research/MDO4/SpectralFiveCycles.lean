import MDO4.BlockGapCoordinates

/-! A direct Hessian kernel proof for the pure five-four-cycle class and two
compatible singleton axes. -/

namespace OMA.MDO4.SpectralFiveCycles

open scoped Matrix
open Matrix SpectralCubic SpectralMatching

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

private abbrev Vec := Fin 14 → ℝ

/-- The five four-cycle and two compatible singleton coefficients in the matching basis. -/
def gapBasis (a b c d e f g : ℝ) : Vec :=
  ![2+f+g,1+c+f,1+a+g,1+a+c+e,0,1+d+g,0,g,e,b,1+a+d+g,a,0,0]

private def k₀ (y : Vec) : ℝ := (hessian ones *ᵥ y) 0
private def k₁ (y : Vec) : ℝ := (hessian ones *ᵥ y) 2
private def k₂ (y : Vec) : ℝ := (hessian ones *ᵥ y) 3
private def k₃ (y : Vec) : ℝ := (hessian ones *ᵥ y) 6

private theorem quadratic_four_coordinates (y : Vec) :
    quadratic y = -2*(k₀ y)^2-2*k₀ y*k₁ y+2*k₀ y*k₃ y+2*k₁ y*k₂ y+2*k₁ y*k₃ y+2*(k₂ y)^2 := by
  simp [quadratic, polar, k₀, k₁, k₂, k₃, hessian, ones, mulVec, dotProduct, sum14]
  ring

private def rowWeights (e : ℝ) : Vec := ![1+e,0,0,0,0,0,0,-e,-e,0,0,0,1+e,0]

private theorem rowWeights_in_kernel (a b c d e f g : ℝ) :
    hessian (gapBasis a b c d e f g) *ᵥ rowWeights e = 0 := by
  funext i
  fin_cases i <;> simp [gapBasis, rowWeights, hessian, mulVec, dotProduct, sum14] <;> ring

private theorem weighted_row (e : ℝ) (y : Vec) :
    polar (rowWeights e) ones y = e*(k₁ y+k₂ y)+(1+e)*k₃ y := by
  simp [polar, k₁, k₂, k₃, rowWeights, hessian, ones, mulVec, dotProduct, sum14]
  ring

private theorem summed_row (a b c d e f g : ℝ) (y : Vec) :
    polar ones (gapBasis a b c d e f g) y =
      (a+b-c-d)*k₀ y+(1+a+b)*k₁ y+(2+a+b+c+d+e)*k₂ y-(a+b)*k₃ y := by
  simp [polar, k₀, k₁, k₂, k₃, gapBasis, hessian, ones, mulVec, dotProduct, sum14]
  ring

private theorem polar_height_shift (v g y : Vec) (M : ℝ) :
    polar v (M • ones - g) y = M*polar v ones y - polar v g y := by
  simp only [polar]
  have he : hessian (M • ones - g) *ᵥ y =
      M • (hessian ones *ᵥ y) - hessian g *ᵥ y := by
    rw [hessian_mulVec_swap (M • ones - g), mulVec_sub, mulVec_smul,
      hessian_mulVec_swap y ones, hessian_mulVec_swap y g]
  rw [he, dotProduct_sub, dotProduct_smul, smul_eq_mul]

private theorem kernel_linear_constraints (a b c d e f g M : ℝ) (hM : M ≠ 0) (y : Vec)
    (hy : hessian (M • ones - gapBasis a b c d e f g) *ᵥ y = 0) :
    ((a+b)-(c+d))*k₀ y+(1+(a+b))*k₁ y+(2+(a+b)+(c+d)+e)*k₂ y-(a+b)*k₃ y = 0 ∧
      e*(k₁ y+k₂ y)+(1+e)*k₃ y = 0 := by
  have hz v : polar v (M • ones - gapBasis a b c d e f g) y = 0 := by
    simp [polar, hy]
  have h1 := hz ones
  have h2 := hz (rowWeights e)
  have hu : polar ones ones y = 0 := by
    rw [polar_exchange_outer]
    simp [polar, hessian_ones_mulVec_ones]
  have hv : polar (rowWeights e) (gapBasis a b c d e f g) y = 0 := by
    rw [polar_exchange_outer]
    simp [polar, rowWeights_in_kernel]
  rw [polar_height_shift, hu, summed_row] at h1
  rw [polar_height_shift, hv, weighted_row, sub_zero] at h2
  exact ⟨by linear_combination -h1, (mul_eq_zero.mp h2).resolve_left hM⟩

private theorem quadratic_of_linear_constraints (A B e : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 ≤ e)
    (y : Vec) (h₁ : (A-B)*k₀ y+(1+A)*k₁ y+(2+A+B+e)*k₂ y-A*k₃ y = 0)
    (h₂ : e*(k₁ y+k₂ y)+(1+e)*k₃ y = 0) : quadratic y ≤ 0 := by
  let U := 1+e
  let L := U*(1+A)+A*e
  let T := B-A
  let S := 1+B+e
  let x := k₀ y
  let z := k₂ y
  let W := k₁ y+k₂ y
  let p := -2*L^2 - 2*(U+e)*L*T - 2*e*U*T^2
  let q := 2*L^2 + 2*(U+e)*L*(S+T) + 4*e*U*T*S
  let r := -2*(U+e)*L*S - 2*e*U*S^2
  have hU : 0 < U := by dsimp only [U]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hS : 0 < S := by dsimp only [S]; positivity
  have hr : r < 0 := by
    have hneg : 0 < 2*(U+e)*L*S := by positivity
    have hnonneg : 0 ≤ 2*e*U*S^2 := by positivity
    dsimp only [r]
    linarith
  have hsolve : L*W = U*(T*x-S*z) := by
    dsimp only [U,L,T,S,W,x,z]
    linear_combination (1+e)*h₁ + A*h₂
  have hK : U*quadratic y = -2*U*x^2+2*U*x*z-2*(U+e)*x*W+2*(U+e)*z*W-2*e*W^2 := by
    rw [quadratic_four_coordinates]
    dsimp only [U,x,z,W]
    linear_combination (2*k₀ y+2*k₁ y)*h₂
  have hcert : L^2*quadratic y = p*x^2+q*x*z+r*z^2 := by
    apply mul_left_cancel₀ hU.ne'
    calc
      _ = -2*U*L^2*x^2+2*U*L^2*x*z-2*(U+e)*L*x*(L*W)+
          2*(U+e)*L*z*(L*W)-2*e*(L*W)^2 := by linear_combination L^2*hK
      _ = _ := by rw [hsolve]; dsimp only [p,q,r]; ring
  have hdet : 4*p*r-q^2 = 16*e*U*L^2*(A*B+A*e+A+B*e+B+e+1) := by
    dsimp only [p,q,r,U,L,T,S]
    ring
  have hdet_nonneg : 0 ≤ 4*p*r-q^2 := by rw [hdet]; positivity
  have hsign : 0 ≤ 4*r*(L^2*quadratic y) := by
    rw [hcert]
    have h : 4*r*(p*x^2+q*x*z+r*z^2) = (2*r*z+q*x)^2 + (4*p*r-q^2)*x^2 := by ring
    rw [h]
    positivity
  by_contra! hpos
  have hneg : 4*r*(L^2*quadratic y) < 0 := mul_neg_of_neg_of_pos (by linarith) (by positivity)
  exact not_lt_of_ge hsign hneg

/-- On this slice the height quadratic is nonpositive on the kernel at any nonzero height. -/
theorem kernel_quadratic_nonpos (a b c d e f g M : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hM : M ≠ 0) (y : Vec)
    (hy : hessian (M • ones - gapBasis a b c d e f g) *ᵥ y = 0) : quadratic y ≤ 0 := by
  obtain ⟨h₁, h₂⟩ := kernel_linear_constraints a b c d e f g M hM y hy
  exact quadratic_of_linear_constraints (a+b) (c+d) e (by positivity) (by positivity) he y h₁ h₂

private theorem quadratic_gap (a b c d e f g : ℝ) :
    quadratic (gapBasis a b c d e f g) =
      2*(1+a+b+c+d+e+a*c+a*d+a*e+b*c+b*d+b*e+c*e+d*e) := by
  simp [quadratic, polar, gapBasis, hessian, ones, mulVec, dotProduct, sum14]
  ring

private theorem cubic_gap (a b c d e f g : ℝ) :
    cubic (gapBasis a b c d e f g) =
      6*(1+a+b+c+d+a*b+a*c+a*d+b*c+b*d+c*d+a*b*c+a*b*d+a*c*d+b*c*d+
        e*(1+a+d)*(1+b+c)+f*(1+a+d+e+a*d+a*e+d*e)+
        g*(1+b+c+e+b*c+b*e+c*e)+f*g*(1+e)) := by
  simp [cubic, polar, gapBasis, hessian, mulVec, dotProduct, sum14]
  ring

private theorem quadratic_negShift (M : ℝ) (g : Vec) : quadratic (M • ones - g) = quadratic g := by
  have hz : ones ⬝ᵥ (hessian ones *ᵥ g) = 0 := by
    change polar ones ones g = 0
    rw [polar_exchange_outer]
    simp [polar, hessian_ones_mulVec_ones]
  unfold quadratic polar
  rw [mulVec_sub, mulVec_smul, hessian_ones_mulVec_ones, smul_zero, zero_sub,
    sub_dotProduct, smul_dotProduct, dotProduct_neg, hz]
  simp

/-- The slice excludes complex matching lifts for all nonnegative ordinary coefficients. -/
theorem no_matching_lift (a b c d e f g M : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    ¬ ∃ z : Fin 14 → ℂ,
      (fun i => (z i).re) = M • ones - gapBasis a b c d e f g ∧ hessian z *ᵥ z = 0 := by
  rintro ⟨z, hre, hz⟩
  let x := M • ones - gapBasis a b c d e f g
  let y : Vec := fun i => (z i).im
  obtain ⟨hy, hmatch⟩ := real_imag_quadrics z hz
  change (hessian (fun i => (z i).re) *ᵥ y = 0) at hy
  change hessian (fun i => (z i).re) *ᵥ (fun i => (z i).re) = hessian y *ᵥ y at hmatch
  rw [hre] at hy hmatch
  have hcy : cubic x = 0 := by
    rw [cubic, polar_eq_of_quadrics x y hmatch x]
    change hessian x *ᵥ y = 0 at hy
    simp [polar, hy]
  have hg₃ : 0 < cubic (gapBasis a b c d e f g) := by rw [cubic_gap]; positivity
  have hg₂ : 0 < quadratic (gapBasis a b c d e f g) := by rw [quadratic_gap]; positivity
  have hM : M ≠ 0 := by
    intro h
    change cubic (M • ones - gapBasis a b c d e f g) = 0 at hcy
    rw [cubic_negShift, h] at hcy
    linarith
  have hk := kernel_quadratic_nonpos a b c d e f g M ha hb hc hd he hM y hy
  have hsame : quadratic x = quadratic y := polar_eq_of_quadrics _ _ hmatch ones
  rw [show x = M • ones - gapBasis a b c d e f g from rfl, quadratic_negShift] at hsame
  linarith

/-- The canonical gap in the twenty-four permutation coordinates. -/
def gap24 (a b c d e f g : ℝ) (p : Fin 24) : ℝ :=
  BlockGapCoordinates.exceptional p + a * BlockGapCoordinates.ordinary 7 p +
    b * BlockGapCoordinates.ordinary 8 p + c * BlockGapCoordinates.ordinary 9 p +
    d * BlockGapCoordinates.ordinary 10 p + e * BlockGapCoordinates.ordinary 11 p +
    f * BlockGapCoordinates.ordinary 4 p + g * BlockGapCoordinates.ordinary 6 p

private def referenceInt : Fin 14 → ℤ := ![2,1,1,1,0,1,0,0,0,0,1,0,0,0]
private def firstInt : Fin 14 → ℤ := ![0,0,1,1,0,0,0,0,0,0,1,1,0,0]
private def secondInt : Fin 14 → ℤ := ![0,0,0,0,0,0,0,0,0,1,0,0,0,0]
private def thirdInt : Fin 14 → ℤ := ![0,1,0,1,0,0,0,0,0,0,0,0,0,0]
private def fourthInt : Fin 14 → ℤ := ![0,0,0,0,0,1,0,0,0,0,1,0,0,0]
private def fifthInt : Fin 14 → ℤ := ![0,0,0,1,0,0,0,0,1,0,0,0,0,0]
private def sixthInt : Fin 14 → ℤ := ![1,1,0,0,0,0,0,0,0,0,0,0,0,0]
private def seventhInt : Fin 14 → ℤ := ![1,0,1,0,0,1,0,1,0,0,1,0,0,0]

private theorem basis_rows : ∀ i : Fin 14,
    BlockGapCoordinates.exceptionalInt (basisIndex i) = referenceInt i ∧
    BlockGapCoordinates.ordinaryInt 7 (basisIndex i) = firstInt i ∧
    BlockGapCoordinates.ordinaryInt 8 (basisIndex i) = secondInt i ∧
    BlockGapCoordinates.ordinaryInt 9 (basisIndex i) = thirdInt i ∧
    BlockGapCoordinates.ordinaryInt 10 (basisIndex i) = fourthInt i ∧
    BlockGapCoordinates.ordinaryInt 11 (basisIndex i) = fifthInt i ∧
    BlockGapCoordinates.ordinaryInt 4 (basisIndex i) = sixthInt i ∧
    BlockGapCoordinates.ordinaryInt 6 (basisIndex i) = seventhInt i := by
  decide +kernel

private theorem gap24_basis (a b c d e f g : ℝ) (i : Fin 14) :
    gap24 a b c d e f g (basisIndex i) = gapBasis a b c d e f g i := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := basis_rows i
  simp only [gap24, BlockGapCoordinates.exceptional, BlockGapCoordinates.ordinary,
    h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
  fin_cases i <;> norm_num [referenceInt, firstInt, secondInt, thirdInt, fourthInt, fifthInt,
    sixthInt, seventhInt, gapBasis]

/-- No complex rank-two product array realizes a positive multiple of a gap from this slice. -/
theorem no_rank_two_of_scaled_gap (a b c d e f g M μ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hμ : 0 < μ)
    (A : Matrix (Fin 4) (Fin 4) ℂ) (hr : A.rank ≤ 2)
    (hgap : ∀ p, M - (products A p).re = μ * gap24 a b c d e f g p) : False := by
  let z := ((μ⁻¹ : ℝ) : ℂ) • coordinates A
  have hz : hessian z *ᵥ z = 0 := by
    simp only [z, hessian_smul, smul_mulVec, mulVec_smul,
      hessian_coordinates_of_rank_le_two A hr, smul_zero]
  have hreal : (fun i => (z i).re) = (M/μ) • ones - gapBasis a b c d e f g := by
    funext i
    have h := hgap (basisIndex i)
    rw [gap24_basis] at h
    change (((μ⁻¹ : ℝ) : ℂ) * coordinates A i).re = (M/μ)*1 - gapBasis a b c d e f g i
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_one]
    change μ⁻¹ * (products A (basisIndex i)).re = M/μ - gapBasis a b c d e f g i
    calc
      _ = μ⁻¹ * (M - μ * gapBasis a b c d e f g i) := by congr 1; linarith only [h]
      _ = _ := by field_simp
  exact no_matching_lift a b c d e f g (M/μ) ha hb hc hd he hf hg ⟨z,hreal,hz⟩

end OMA.MDO4.SpectralFiveCycles
