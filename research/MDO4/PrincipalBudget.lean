import MDO4.SpectralOrbit

/-! Restrictions on principal coefficients of a strictly violating gap. -/

namespace OMA.MDO4.SpectralOrbit

/-- With two pair-product lower bounds, a strict budget bounds one coefficient
times the sum of the other two. The second or third coefficient may vanish. -/
theorem principal_star_budget {τ A B C x y z : ℝ} (hτ : 0 < τ) (hA : 0 ≤ A)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hAB : τ^2 ≤ A*B) (hAC : τ^2 ≤ A*C)
    (hcost : x*A + y*B + z*C < 2*τ) : x*(y+z) < 1 := by
  have hA' : 0 < A := by
    rcases hA.eq_or_lt with h | h
    · rw [← h, zero_mul] at hAB
      nlinarith only [hAB, sq_pos_of_pos hτ]
    · exact h
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  · have hsum : x*A^2+(y+z)*τ^2 < 2*τ*A := by
      nlinarith only [mul_lt_mul_of_pos_right hcost hA',
        mul_le_mul_of_nonneg_left hAB hy, mul_le_mul_of_nonneg_left hAC hz]
    by_contra! hbig
    nlinarith only [mul_lt_mul_of_pos_left hsum h, sq_nonneg (x*A-τ),
      mul_le_mul_of_nonneg_right hbig (sq_nonneg τ)]

/-- For a genuine unitary and three principal block masses, strict support
failure forces the stated inequality in the ordinary block coordinates. -/
theorem unitary_principal_star_budget (U : Unitary4) (i j k : Fin 4)
    (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hij : i ≠ j) (hik : i ≠ k)
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hτ : 0 < obstruction (weight U))
    (hcost : x*principal (weight U) i + y*principal (weight U) j +
      z*principal (weight U) k < 2*obstruction (weight U)) : x*(y+z) < 1 := by
  have hP (n : Fin 4) (hn : n ≠ 0) (hin : i ≠ n) :
      obstruction (weight U)^2 ≤ principal (weight U) i * principal (weight U) n := by
    have hp := mul_nonneg (principal_nonnegative U i hi) (principal_nonnegative U n hn)
    rw [← Real.sq_sqrt hp]
    exact (sq_le_sq₀ hτ.le (Real.sqrt_nonneg _)).2
      (obstruction_le_principal_of_indices U i n hi hn hin)
  exact principal_star_budget hτ (principal_nonnegative U i hi)
    hx hy hz (hP j hj hij) (hP k hk hik) hcost

/-- Pay a part of the cost using the lower bound on a principal pair. -/
theorem reserve_principal_pair {τ A B : ℝ} (hA : 0 < A) (hAB : τ^2 ≤ A*B) (x : ℝ) :
    2*τ*x ≤ x^2*A+B := by
  apply (mul_le_mul_iff_of_pos_right hA).1
  nlinarith only [hAB, sq_nonneg (x*A-τ)]

/-- After removing other principal axes, the distinguished coefficient stays
fixed and all residual costs are increased by the reciprocal of the slack. -/
theorem compress_principal_budget {τ A B C a b c r : ℝ}
    (hτ : 0 < τ) (hA : 0 < A) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hAB : τ^2 ≤ A*B) (hAC : τ^2 ≤ A*C) (hcost : a*A+b*B+c*C+r < 2*τ) :
    0 < 1-a*(b+c) ∧ a*A+r/(1-a*(b+c)) < 2*τ := by
  have hu := sub_pos.mpr (principal_star_budget hτ hA.le ha hb hc hAB hAC (by linarith))
  have h : r < (2*τ-a*A)*(1-a*(b+c)) := by
    nlinarith only [hcost, mul_le_mul_of_nonneg_left (reserve_principal_pair hA hAB a) hb,
      mul_le_mul_of_nonneg_left (reserve_principal_pair hA hAC a) hc]
  exact ⟨hu, by linarith only [(div_lt_iff₀ hu).2 h]⟩

/-- Exact projection of three positive masses constrained by their three
pair products. Coefficients are normalized so that the obstruction is one. -/
theorem principal_budget_region (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 1 ≤ A*B ∧ 1 ≤ A*C ∧ 1 ≤ B*C ∧
      a*A+b*B+c*C < 2) ↔
    (a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ a+b+c < 2) ∨
    (1 ≤ a ∧ a*(b+c) < 1) ∨ (1 ≤ b ∧ b*(a+c) < 1) ∨
    (1 ≤ c ∧ c*(a+b) < 1) := by
  constructor
  · rintro ⟨A,B,C,hA,hB,hC,hAB,hAC,hBC,hcost⟩
    have star {x y z X Y Z : ℝ} (hX : 0 < X) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
        (hXY : 1 ≤ X*Y) (hXZ : 1 ≤ X*Z) (h : x*X+y*Y+z*Z < 2) : x*(y+z) < 1 :=
      principal_star_budget (τ := 1) zero_lt_one hX.le hx hy hz (by simpa using hXY)
        (by simpa using hXZ) (by simpa using h)
    by_cases h₁ : 1 ≤ a
    · exact Or.inr (Or.inl ⟨h₁, star hA ha hb hc hAB hAC hcost⟩)
    by_cases h₂ : 1 ≤ b
    · exact Or.inr (Or.inr (Or.inl ⟨h₂, star (Y := A) (Z := C) hB hb ha hc (by simpa [mul_comm] using hAB)
        hBC (by linarith)⟩))
    by_cases h₃ : 1 ≤ c
    · exact Or.inr (Or.inr (Or.inr ⟨h₃, star (Y := A) (Z := B) hC hc ha hb (by simpa [mul_comm] using hAC)
        (by simpa [mul_comm] using hBC) (by linarith)⟩))
    refine Or.inl ⟨le_of_not_ge h₁, le_of_not_ge h₂, le_of_not_ge h₃, ?_⟩
    by_contra! hsum
    have pair {X Y : ℝ} (hX : 0 < X) (hXY : 1 ≤ X*Y) : 2 ≤ X+Y := by
      simpa using reserve_principal_pair (τ := 1) hX (by simpa using hXY) 1
    have hab : 0 ≤ a+b-c := by linarith
    have hac : 0 ≤ a+c-b := by linarith
    have hbc : 0 ≤ b+c-a := by linarith
    nlinarith only [hsum,hcost,mul_le_mul_of_nonneg_right (pair hA hAB) hab,
      mul_le_mul_of_nonneg_right (pair hA hAC) hac, mul_le_mul_of_nonneg_right (pair hB hBC) hbc]
  · rintro (⟨_,_,_,h⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩)
    · exact ⟨1,1,1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by simpa using h⟩
    · have hp : 0 < a := by linarith
      refine ⟨1/a,a,a,by positivity,hp,hp,?_,?_,?_,?_⟩
      · simp [hp.ne']
      · simp [hp.ne']
      · nlinarith only [mul_le_mul h h (by norm_num : (0:ℝ) ≤ 1) hp.le]
      · rw [mul_one_div_cancel hp.ne']
        linarith only [k]
    · have hp : 0 < b := by linarith
      refine ⟨b,1/b,b,hp,by positivity,hp,?_,?_,?_,?_⟩
      · simp [hp.ne']
      · nlinarith only [mul_le_mul h h (by norm_num : (0:ℝ) ≤ 1) hp.le]
      · simp [hp.ne']
      · rw [mul_one_div_cancel hp.ne']
        linarith only [k]
    · have hp : 0 < c := by linarith
      refine ⟨c,c,1/c,hp,hp,by positivity,?_,?_,?_,?_⟩
      · nlinarith only [mul_le_mul h h (by norm_num : (0:ℝ) ≤ 1) hp.le]
      · simp [hp.ne']
      · simp [hp.ne']
      · rw [mul_one_div_cancel hp.ne']
        linarith only [k]

/-- If a nonprincipal cost has a lower bound after multiplication by the
principal mass, it can pay for a uniform increase of the remaining costs. -/
theorem compress_by_mass_bound {τ P a h R S : ℝ} (hP : 0 < P)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hS : 0 ≤ S)
    (hR : h*τ^2 ≤ P*R) (hcost : a*P+R+S < 2*τ) :
    0 < 1-a*h ∧ a*P+S/(1-a*h) < 2*τ := by
  have hsum : a*P^2+h*τ^2 < 2*τ*P := by
    nlinarith only [hR, mul_lt_mul_of_pos_right hcost hP, mul_nonneg hS hP.le]
  have hu : 0 < 1-a*h := by
    rcases ha.eq_or_lt with h0 | h0
    · simp [← h0]
    · by_contra! hbad
      have hbig : 1 ≤ a*h := by linarith
      nlinarith only [mul_lt_mul_of_pos_left hsum h0, sq_nonneg (a*P-τ),
        mul_le_mul_of_nonneg_right hbig (sq_nonneg τ)]
  have reserve : 2*τ*a*h ≤ a^2*h*P+R := by
    apply (mul_le_mul_iff_of_pos_right hP).1
    nlinarith only [hR, mul_nonneg hh (sq_nonneg (a*P-τ))]
  have bound : S < (2*τ-a*P)*(1-a*h) := by nlinarith only [hcost,reserve]
  exact ⟨hu, by linarith only [(div_lt_iff₀ hu).2 bound]⟩

/-- Coefficients on two compatible squared block roots give a harmonic
lower bound on their combined cost after multiplying by the principal mass. -/
theorem harmonic_root_budget {τ A B F s t : ℝ} (hτ : 0 ≤ τ) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hF : 0 ≤ F) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s+t)
    (h : τ ≤ A*(B+F)) : (s*t/(s+t))*τ^2 ≤ A^2*(s*B^2+t*F^2) := by
  have root := (sq_le_sq₀ hτ (mul_nonneg hA (add_nonneg hB hF))).2 h
  have hcs : s*t*(B+F)^2 ≤ (s+t)*(s*B^2+t*F^2) := by
    nlinarith only [sq_nonneg (s*B-t*F)]
  rw [div_mul_eq_mul_div, div_le_iff₀ hst]
  nlinarith only [mul_le_mul_of_nonneg_left root (mul_nonneg hs ht),
    mul_le_mul_of_nonneg_left hcs (sq_nonneg A)]

/-- The strict unitary budget bounds the simultaneous cost of two other
principal axes and a compatible singleton and crossed pair. -/
theorem principal_harmonic_star {τ A B C Y F a b c y f : ℝ}
    (hτ : 0 < τ) (hA : 0 < A) (hY : 0 ≤ Y) (hF : 0 ≤ F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hy : 0 ≤ y) (hf : 0 ≤ f) (hsum : 0 < y+f)
    (hAB : τ^2 ≤ A^2*B) (hAC : τ^2 ≤ A^2*C) (hroot : τ ≤ A*(Y+F))
    (hcost : a*A^2+b*B+c*C+y*Y^2+f*F^2 < 2*τ) :
    a*(b+c+y*f/(y+f)) < 1 := by
  have hr := harmonic_root_budget hτ.le hA.le hY hF hy hf hsum hroot
  have bound : (b+c+y*f/(y+f))*τ^2 ≤ A^2*(b*B+c*C+y*Y^2+f*F^2) := by
    nlinarith only [hr,mul_le_mul_of_nonneg_left hAB hb,mul_le_mul_of_nonneg_left hAC hc]
  have hpos : 0 ≤ b+c+y*f/(y+f) :=
    add_nonneg (add_nonneg hb hc) (div_nonneg (mul_nonneg hy hf) hsum.le)
  have h := compress_by_mass_bound (τ := τ) (S := 0) (sq_pos_of_pos hA) ha hpos
    (le_refl 0) bound (by linarith only [hcost])
  exact sub_pos.mp h.1

/-- A single principal mass bounds the sum of the harmonic costs of two
disjoint singleton-pair groups together with another principal cost. -/
theorem principal_disjoint_harmonic_star {τ A B Y Z F G a b y z f g : ℝ}
    (hτ : 0 < τ) (hA : 0 < A) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y) (hz : 0 ≤ z) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h₁ : 0 < y+f) (h₂ : 0 < z+g) (hAB : τ^2 ≤ A^2*B)
    (hYF : τ ≤ A*(Y+F)) (hZG : τ ≤ A*(Z+G))
    (hcost : a*A^2+b*B+y*Y^2+f*F^2+z*Z^2+g*G^2 < 2*τ) :
    a*(b+y*f/(y+f)+z*g/(z+g)) < 1 := by
  have first := harmonic_root_budget hτ.le hA.le hY hF hy hf h₁ hYF
  have second := harmonic_root_budget hτ.le hA.le hZ hG hz hg h₂ hZG
  have bound : (b+y*f/(y+f)+z*g/(z+g))*τ^2 ≤ A^2*(b*B+y*Y^2+f*F^2+z*Z^2+g*G^2) := by
    nlinarith only [first,second,mul_le_mul_of_nonneg_left hAB hb]
  have hpos : 0 ≤ b+y*f/(y+f)+z*g/(z+g) := by positivity
  exact sub_pos.mp (compress_by_mass_bound (τ := τ) (S := 0) (sq_pos_of_pos hA)
    ha hpos (le_refl 0) bound (by linarith only [hcost])).1

/-- The mixed factor for the three principal indicators and the two
crossed indicators 3142 and 2413. The first inputs are a+b and ab. -/
def threePrincipalCrossedFactor (x y c d e : ℝ) : ℝ :=
  (1+c)*(1-y-c*x+2*y*c)+(d+e)*(1+c+c^2-y*(c^2-c+1)-c*x)+
    d*e*(1-c)*(1+2*c-y-c*x)

/-- The crossed-pair quadratic matrix bound and a strict cost imply the
positive polynomial used in the three- and five-axis certificates. -/
theorem crossed_pair_cost_pos {τ A F G a d e : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hmatrix : 2*τ ≤ A^2+2*A*(F+G)+2*F*G)
    (hcost : a*A^2+d*F^2+e*G^2 < 2*τ) :
    0 < (1+d)*(1+e)+a*(1-d*e) := by
  by_contra! h
  have hde : 1 < d*e := by
    by_contra! small
    have hprod := mul_nonneg ha (sub_nonneg.mpr small)
    have positive : 0 < (1+d)*(1+e) := by positivity
    linarith
  have hd' : 0 < d := by
    rcases hd.eq_or_lt with h | h
    · norm_num [← h] at hde
    · exact h
  let diff := a*A^2+d*F^2+e*G^2-(A^2+2*A*(F+G)+2*F*G)
  have negative : diff < 0 := by dsimp [diff]; linarith
  have identity : d*(d*e-1)*diff =
      (d*e-1)*(d*F-G-A)^2+((d*e-1)*G-(d+1)*A)^2+
      d*A^2*(-((1+d)*(1+e)+a*(1-d*e))) := by
    dsimp [diff]
    ring
  have nonnegative : 0 ≤ d*(d*e-1)*diff := by
    rw [identity]
    exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hde.le) (sq_nonneg _))
      (sq_nonneg _)) (mul_nonneg (mul_nonneg hd (sq_nonneg A)) (neg_nonneg.mpr h))
  exact (not_lt_of_ge nonnegative) (mul_neg_of_pos_of_neg (mul_pos hd' (sub_pos.mpr hde)) negative)

/-- Move a principal cost onto the smaller of that mass root and a singleton
root. This gives the shifted CCF bound used on the final mixed support. -/
theorem shifted_singleton_cost_pos {τ A X Y F a x y f : ℝ}
    (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hF : 0 ≤ F)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : 0 ≤ f)
    (hpair : 2*τ ≤ F^2+2*F*(X+Y)+2*X*Y) (hroot : τ ≤ A*(X+F))
    (hcost : a*A^2+x*X^2+y*Y^2+f*F^2 < 2*τ) :
    0 < (1+x)*(1+(y+a))+f*(1-x*(y+a)) := by
  rcases le_total Y A with h | h
  · apply crossed_pair_cost_pos hf hx (add_nonneg hy ha) hpair
    nlinarith only [hcost,mul_le_mul_of_nonneg_left ((sq_le_sq₀ hY hA).2 h) ha]
  · have bound : 2*τ ≤ F^2+2*F*(X+A)+2*X*A := by
      nlinarith only [hroot,sq_nonneg F,mul_nonneg hF hX]
    apply crossed_pair_cost_pos hf hx (add_nonneg hy ha) bound
    nlinarith only [hcost,mul_le_mul_of_nonneg_left ((sq_le_sq₀ hA hY).2 h) hy]

/-- The retained principal, a singleton and its crossed pair bound the
principal coefficient by the sum of the two reciprocal costs. -/
theorem reciprocal_mixed_budget {τ A X F a x f : ℝ}
    (hτ : 0 < τ) (hA : 0 < A) (hX : 0 ≤ X) (hF : 0 ≤ F)
    (ha : 0 ≤ a) (hx : 0 < x) (hf : 0 < f) (hroot : τ ≤ A*(X+F))
    (hcost : a*A^2+x*X^2+f*F^2 < 2*τ) : a < 1/x+1/f := by
  have hsum : 0 < x+f := add_pos hx hf
  have bound := harmonic_root_budget hτ.le hA.le hX hF hx.le hf.le hsum hroot
  have h := compress_by_mass_bound (τ := τ) (S := 0) (sq_pos_of_pos hA) ha
    (show 0 ≤ x*f/(x+f) by positivity) (le_refl 0) bound (by linarith only [hcost])
  have hratio : a*(x*f/(x+f)) < 1 := sub_pos.mp h.1
  rw [← mul_div_assoc,div_lt_iff₀ hsum] at hratio
  rw [div_add_div _ _ hx.ne' hf.ne',lt_div_iff₀ (mul_pos hx hf)]
  linarith only [hratio]

/-- Merging onto the cheaper of the first two principal blocks gives the
four-axis premise. The last premise is the compatible three-axis cost test. -/
theorem three_principal_crossed_pos {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h₁ : a*(b+c) < 1) (h₂ : b*(a+c) < 1) (h₃ : c*(a+b) < 1)
    (hfour : 0 < threePrincipalCrossedFactor (a+b) 0 c d e)
    (hpair : 0 < (1+d)*(1+e)+c*(1-d*e)) :
    0 < threePrincipalCrossedFactor (a+b) (a*b) c d e := by
  have hy : a*b < 1 := by nlinarith only [h₁,mul_nonneg ha hc]
  by_cases hx : a+b ≤ 2
  · have identity : threePrincipalCrossedFactor (a+b) (a*b) c d e =
        (1-a*b)*threePrincipalCrossedFactor (a+b) 0 c d e+
        a*b*c*(2-(a+b))*((1+d)*(1+e)+c*(1-d*e)) := by
      unfold threePrincipalCrossedFactor
      ring
    rw [identity]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hy) hfour)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc)
        (sub_nonneg.mpr hx)) hpair.le)
  · have hc' : c < 1 := by
      by_contra! h
      nlinarith only [h₃, mul_le_mul_of_nonneg_right h (add_nonneg ha hb),hx]
    have main {A B : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hAB : A*B < 1)
        (hstar : A*(B+c) < 1) : 0 < threePrincipalCrossedFactor (A+B) (A*B) c d e := by
      have hB' : B < 1 := by nlinarith only [hAB,mul_le_mul_of_nonneg_right hA hB]
      have hbase : 0 < 1-A*B-c*(A+B)+2*(A*B)*c := by
        nlinarith only [hstar,mul_nonneg (show 0 ≤ 2*A-1 by linarith) (mul_nonneg hB hc)]
      have hmid : 0 < 1+c+c^2-A*B*(c^2-c+1)-c*(A+B) := by
        nlinarith only [hstar,mul_nonneg hc (sub_nonneg.mpr hB'.le),
          mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hAB.le),
          mul_nonneg (mul_nonneg (by linarith : 0 ≤ A) hB) hc]
      have hlast : 0 < 1+2*c-A*B-c*(A+B) := by
        nlinarith only [hstar,mul_nonneg hc (show 0 ≤ 2-B by linarith)]
      unfold threePrincipalCrossedFactor
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (mul_pos (by linarith) hbase) (mul_nonneg (add_nonneg hd he) hmid.le))
        (mul_nonneg (mul_nonneg (mul_nonneg hd he) (sub_nonneg.mpr hc'.le)) hlast.le)
    rcases le_total a b with h | h
    · simpa only [add_comm b a,mul_comm b a] using
        main (A := b) (B := a) (by linarith) ha (by simpa [mul_comm] using hy) h₂
    · exact main (by linarith) hb hy h₁

end OMA.MDO4.SpectralOrbit
