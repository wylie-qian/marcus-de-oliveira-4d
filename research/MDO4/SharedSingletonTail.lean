import MDO4.SharedSingletonCoordinates
import MDO4.QuadraticParameter

/-! Separate the two crossed coefficients from the four principal and reciprocal parameters. -/
namespace OMA.MDO4.SharedSingletonTail

open SharedReciprocal (Branch)
open SharedSingletonCoordinates (upper lower Parameters)
open SectionPolynomial (Term value)
open QuadraticParameter (part scale)
open scoped BigOperators

def boundedD : Branch → Bool
  | .high => true
  | _ => false

def boundedE : Branch → Bool
  | .low => false
  | _ => true

noncomputable def singleton (b : Branch) (k l r : ℝ) : ℝ :=
  match b with
  | .low => 1/(k+r)
  | .middle => (1+r)/(l+k*r)
  | .high => (1+r)/l

noncomputable def amplitudeD (b : Branch) (l r : ℝ) : ℝ :=
  match b with
  | .high => (1+r)/(l*r)
  | _ => 1

noncomputable def amplitudeE (b : Branch) (k l r : ℝ) : ℝ :=
  match b with
  | .low => 1
  | .middle => (1+r)/(k-l)
  | .high => (1+r)/(k-l+k*r)

noncomputable def amplitudes (b : Branch) (x : Fin 6 → ℝ) (r : ℝ) : Fin 6 → ℝ :=
  ![x 0,x 1,x 2,x 3,amplitudeD b (lower x) r,amplitudeE b (upper x) (lower x) r]

theorem scalar {b : Branch} {k l y d e : ℝ} {z : Fin 3 → ℝ}
    (hk : 0 < k) (hl : 0 < l) (hy : 0 < y) (hz : ∀ i, 0 ≤ z i)
    (hr : SharedReciprocal.Represents b k l (1/y) d e z) :
    y = singleton b k l (z 0) ∧ 0 < amplitudeD b l (z 0) ∧ 0 < amplitudeE b k l (z 0) ∧
    d*scale (boundedD b) (z 2) = amplitudeD b l (z 0)*z 2 ∧
    e*scale (boundedE b) (z 1) = amplitudeE b k l (z 0)*z 1 := by
  have h₀ := hz 0
  have h₁ : 0 < 1+z 0 := by linarith only [h₀]
  cases b with
  | low =>
    obtain ⟨hp,he,hd⟩ := hr
    refine ⟨?_,zero_lt_one,zero_lt_one,?_,?_⟩
    · change y = 1/(k+z 0)
      rw [← hp]
      simp
    · simpa [boundedD,amplitudeD,scale] using hd
    · simpa [boundedE,amplitudeE,scale] using he
  | middle =>
    obtain ⟨hgap,hp,he,hd⟩ := hr
    have hden := add_pos_of_pos_of_nonneg hl (mul_nonneg hk.le h₀)
    refine ⟨?_,zero_lt_one,div_pos h₁ hgap,?_,?_⟩
    · change y=(1+z 0)/(l+k*z 0)
      apply (eq_div_iff hden.ne').2
      field_simp [hy.ne'] at hp
      nlinarith only [hp]
    · simpa [boundedD,amplitudeD,scale] using hd
    · change e*(1+z 1)=(1+z 0)/(k-l)*z 1
      field_simp [hgap.ne']
      nlinarith only [he]
  | high =>
    obtain ⟨hr,hgap,hp,he,hd⟩ := hr
    refine ⟨?_,div_pos h₁ (mul_pos hl hr),div_pos h₁ hgap,?_,?_⟩
    · change y=(1+z 0)/l
      apply (eq_div_iff hl.ne').2
      field_simp [hy.ne'] at hp
      nlinarith only [hp]
    · change d*(1+z 2)=(1+z 0)/(l*z 0)*z 2
      field_simp [hl.ne',hr.ne']
      nlinarith only [hd]
    · change e*(1+z 1)=(1+z 0)/(k-l+k*z 0)*z 1
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff hgap.ne').2
      linear_combination he

def coefficient (b : Branch) (i j : Fin 3) : List (Term 6) :=
  part (boundedE b) 5 j (part (boundedD b) 4 i (SixSectionData.terms 5))

set_option maxRecDepth 20000 in
private theorem degree : ∀ u ∈ SixSectionData.terms 5, u.powers 4 ≤ 2 := by decide +kernel

set_option maxRecDepth 20000 in
private theorem sliceDegree (b : Branch) (i : Fin 3) :
    ∀ u ∈ part (boundedD b) 4 i (SixSectionData.terms 5), u.powers 5 ≤ 2 := by
  cases b <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 20000 in
private theorem anchor (b : Branch) (v : Fin 6 → ℝ) :
    value v (coefficient b 0 0) = value (v ∘ SharedSingletonBudget.head) (FourSectionData.terms 0) := by
  have eqn : SectionExpression.checkSlices 3 (.table (coefficient b 0 0))
      (.table (SectionEmbedding.liftTable SharedSingletonBudget.head (FourSectionData.terms 0))) = true := by
    cases b <;> decide +kernel
  simpa only [SectionExpression.Expr.value,SectionEmbedding.value_lift _ SharedSingletonBudget.head.injective] using
    SectionExpression.value_eq_of_checkSlices 3 _ _ eqn v

/-- Any two crossed-coordinate powers besides the constant need only nonnegative values. -/
theorem positive {o sh b x y z} (h : Parameters o sh b x y z) (hx : ∀ i, 0 < x i)
    (h₀ : 0 < value (x ∘ SharedSingletonBudget.head) (FourSectionData.terms 0))
    (hs : ∀ i j : Fin 3, (i,j) ≠ (0,0) → 0 ≤ value (amplitudes b x (z 0)) (coefficient b i j)) :
    0 < value x (SixSectionData.terms 5) := by
  let v := amplitudes b x (z 0)
  let u : Fin 6 → ℝ := ![x 0,x 1,x 2,x 3,v 4,x 5]
  obtain ⟨_,_,_,hd,he⟩ := scalar (div_pos (hx 0) h.upperSlack) (div_pos (hx 2) h.lowerSlack)
    (hx 3) h.reciprocalNonneg h.reciprocal
  have first := QuadraticParameter.expand (boundedD b) 4 x u (z 2) hd
    (by intro k hk; fin_cases k <;> first | rfl | exact (hk rfl).elim) _ degree
  have next (i : Fin 3) := QuadraticParameter.expand (boundedE b) 5 u v (z 1) he
    (by intro k hk; fin_cases k <;> first | rfl | exact (hk rfl).elim) _ (sliceDegree b i)
  have sum : scale (boundedE b) (z 1)^2*(scale (boundedD b) (z 2)^2*value x (SixSectionData.terms 5)) =
      ∑ i : Fin 3, ∑ j : Fin 3, value v (coefficient b i j)*(z 1)^j.val*(z 2)^i.val := by
    rw [first,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc,next i,Finset.sum_mul]
    rfl
  have hva : v ∘ SharedSingletonBudget.head = x ∘ SharedSingletonBudget.head := by
    funext k
    fin_cases k <;> rfl
  have hc : 0 < value v (coefficient b 0 0) := by rw [anchor,hva]; exact h₀
  have hn (i j : Fin 3) : 0 ≤ value v (coefficient b i j)*(z 1)^j.val*(z 2)^i.val := by
    have hq : 0 ≤ value v (coefficient b i j) := by
      by_cases hpair : (i,j) = (0,0)
      · have hi : i = 0 := congrArg Prod.fst hpair
        have hj : j = 0 := congrArg Prod.snd hpair
        subst i
        subst j
        exact hc.le
      · exact hs i j hpair
    exact mul_nonneg (mul_nonneg hq (pow_nonneg (h.reciprocalNonneg 1) _)) (pow_nonneg (h.reciprocalNonneg 2) _)
  have hpos : 0 < ∑ i : Fin 3, ∑ j : Fin 3, value v (coefficient b i j)*(z 1)^j.val*(z 2)^i.val := by
    apply Finset.sum_pos' (fun i _ => Finset.sum_nonneg (fun j _ => hn i j))
    refine ⟨0,Finset.mem_univ _,Finset.sum_pos' (fun j _ => hn 0 j) ⟨0,Finset.mem_univ _,?_⟩⟩
    simpa using hc
  rw [← sum] at hpos
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hpos (sq_nonneg _)) (sq_nonneg _)

end OMA.MDO4.SharedSingletonTail
