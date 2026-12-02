import MDO4.CFFScalar

/-! The eight-coordinate CFF quartic bound and its Hadamard change of variables. -/
namespace OMA.MDO4.CFFQuartic

noncomputable section

def phi (a b c d t u v w : ℝ) : ℝ :=
  2*(a*b*c*d+t*u*v*w)-(a^2*t^2+b^2*u^2+c^2*v^2+d^2*w^2)

def delta (a b c d t u v w : ℝ) : ℝ :=
  (a^2+b^2+c^2+d^2-(t^2+u^2+v^2+w^2))/2

def first (a b c d t u v w : ℝ) : ℝ :=
  (a^2+b^2+t^2+u^2-(c^2+d^2+v^2+w^2))/2

def second (a b c d t u v w : ℝ) : ℝ :=
  (a^2+c^2+t^2+v^2-(b^2+d^2+u^2+w^2))/2

private def m (x y z w : ℝ) : ℝ := max |x+z| |y+w|

private def n (x y z w : ℝ) : ℝ := max |x+w| |y+z|

private theorem product_le {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : x*y ≤ a*b := by
  have h := mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [← abs_mul] at h
  exact (le_abs_self _).trans h

private theorem abs_max_add_sub (x y : ℝ) : max |x+y| |x-y| = |x| + |y| := by
  refine le_antisymm (max_le (abs_add_le _ _) ?_) ?_
  · simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · calc
      |x| + |y| = |x+y| := by rw [abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg (add_nonneg hx hy)]
      _ ≤ _ := le_max_left _ _
  · calc
      |x| + |y| = |x-y| := by rw [abs_of_nonneg hx,abs_of_nonpos hy,abs_of_nonneg (sub_nonneg.mpr (hy.trans hx)),sub_eq_add_neg]
      _ ≤ _ := le_max_right _ _
  · calc
      |x| + |y| = |x-y| := by rw [abs_of_nonpos hx,abs_of_nonneg hy,abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]; ring
      _ ≤ _ := le_max_right _ _
  · calc
      |x| + |y| = |x+y| := by rw [abs_of_nonpos hx,abs_of_nonpos hy,abs_of_nonpos (add_nonpos hx hy),neg_add]
      _ ≤ _ := le_max_left _ _

private theorem product_x (x y z w : ℝ) :
    (x+z)*(x+w) ≤ m x y z w*n x y z w :=
  product_le (le_max_left _ _) (le_max_left _ _)

private theorem product_y (x y z w : ℝ) :
    (y+w)*(y+z) ≤ m x y z w*n x y z w :=
  product_le (le_max_right _ _) (le_max_right _ _)

private theorem product_z (x y z w : ℝ) :
    (x+z)*(y+z) ≤ m x y z w*n x y z w :=
  product_le (le_max_left _ _) (le_max_right _ _)

private theorem product_w (x y z w : ℝ) :
    (y+w)*(x+w) ≤ m x y z w*n x y z w :=
  product_le (le_max_right _ _) (le_max_left _ _)

private theorem negative_pair_pos_sum {x y z w : ℝ} (hS : 0 ≤ x+y+z+w) (h : x*y ≤ 0 ∨ z*w ≤ 0) :
    x*y+z*w ≤ m x y z w*n x y z w := by
  rcases h with h | h
  · by_cases hx : 0 ≤ x
    · nlinarith only [h, product_x x y z w, mul_nonneg hx hS]
    · have hy : 0 ≤ y := by
        by_contra hy
        exact (not_lt_of_ge h) (mul_pos_of_neg_of_neg (lt_of_not_ge hx) (lt_of_not_ge hy))
      nlinarith only [h, product_y x y z w, mul_nonneg hy hS]
  · by_cases hz : 0 ≤ z
    · nlinarith only [h, product_z x y z w, mul_nonneg hz hS]
    · have hw : 0 ≤ w := by
        by_contra hw
        exact (not_lt_of_ge h) (mul_pos_of_neg_of_neg (lt_of_not_ge hz) (lt_of_not_ge hw))
      nlinarith only [h, product_w x y z w, mul_nonneg hw hS]

private theorem negative_pair {x y z w : ℝ} (h : x*y ≤ 0 ∨ z*w ≤ 0) :
    x*y+z*w ≤ m x y z w*n x y z w := by
  rcases le_total 0 (x+y+z+w) with hS | hS
  · exact negative_pair_pos_sum hS h
  · have hs : 0 ≤ -x + -y + -z + -w := by linarith only [hS]
    have h' : -x * -y ≤ 0 ∨ -z * -w ≤ 0 := by simpa only [neg_mul_neg] using h
    simpa only [m,n,neg_mul_neg,← neg_add,abs_neg] using negative_pair_pos_sum hs h'

private theorem all_nonnegative {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    x*y+z*w ≤ m x y z w*n x y z w := by
  rcases le_total x y with h | h
  · nlinarith only [product_y x y z w, mul_le_mul_of_nonneg_right h hy, mul_nonneg hy (add_nonneg hz hw)]
  · nlinarith only [product_x x y z w, mul_le_mul_of_nonneg_left h hx, mul_nonneg hx (add_nonneg hz hw)]

private theorem opposing {x y z w p q r s : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z ≤ 0) (hw : w ≤ 0)
    (hp : r ≤ p) (hq : q ≤ s) (hp' : x*y ≤ (p-r)^2) (hq' : z*w ≤ (q-s)^2) :
    x*y+z*w-(p-q)^2-(r-s)^2 ≤ m x y z w*n x y z w := by
  let A := Real.sqrt (x*y)
  let B := Real.sqrt (z*w)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A^2 = x*y := Real.sq_sqrt (mul_nonneg hx hy)
  have hB2 : B^2 = z*w := Real.sq_sqrt (mul_nonneg_of_nonpos_of_nonpos hz hw)
  have hA' : A ≤ p-r := by
    apply (sq_le_sq₀ hA (sub_nonneg.mpr hp)).mp
    rwa [hA2]
  have hB' : B ≤ s-q := by
    apply (sq_le_sq₀ hB (sub_nonneg.mpr hq)).mp
    rw [hB2]
    nlinarith only [hq']
  have hsum : (A+B)^2 ≤ (p-r+(s-q))^2 :=
    (sq_le_sq₀ (add_nonneg hA hB) (add_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq))).mpr (add_le_add hA' hB')
  have hs := CFFScalar.sqrt_gap hx hy (neg_nonneg.mpr hz) (neg_nonneg.mpr hw)
  simp only [neg_mul_neg,sub_neg_eq_add] at hs
  change (A-B)^2 ≤ 2*m x y z w*n x y z w at hs
  nlinarith only [hs, hsum, hA2, hB2, sq_nonneg ((p-q)+(r-s))]

private theorem ordered_product {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₁ : 0 ≤ a^2-c^2) (h₂ : 0 ≤ b^2-d^2) : c*d ≤ a*b := by
  exact mul_le_mul ((sq_le_sq₀ hc ha).mp (sub_nonneg.mp h₁))
    ((sq_le_sq₀ hd hb).mp (sub_nonneg.mp h₂)) hd ha

private theorem two_nonnegative_or_nonpositive {x y : ℝ} (h : 0 < x*y) :
    (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0) := by
  rcases mul_pos_iff.mp h with h | h
  · exact Or.inl ⟨h.1.le,h.2.le⟩
  · exact Or.inr ⟨h.1.le,h.2.le⟩

set_option maxHeartbeats 1500000 in
private theorem paired_quartic {a b c d t u v w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    let x := a^2-w^2
    let y := d^2-t^2
    let z := b^2-v^2
    let f := c^2-u^2
    phi a b c d t u v w ≤ m x y z f*n x y z f := by
  intro x y z f
  let p := a*d
  let q := b*c
  let r := t*w
  let s := u*v
  have hφ : phi a b c d t u v w = x*y+z*f-(p-q)^2-(r-s)^2 := by
    dsimp only [phi,x,y,z,f,p,q,r,s]
    ring
  rw [hφ]
  by_cases h : x*y ≤ 0 ∨ z*f ≤ 0
  · nlinarith only [negative_pair h, sq_nonneg (p-q), sq_nonneg (r-s)]
  push Not at h
  rcases two_nonnegative_or_nonpositive h.1 with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;>
    rcases two_nonnegative_or_nonpositive h.2 with ⟨hz,hf⟩ | ⟨hz,hf⟩
  · nlinarith only [all_nonnegative hx hy hz hf, sq_nonneg (p-q), sq_nonneg (r-s)]
  · have hp : r ≤ p := by simpa only [r,p,mul_comm t w] using ordered_product ha hd hw ht hx hy
    have hq : q ≤ s := by
      simpa only [q,s,mul_comm u v] using ordered_product hv hu hb hc
        (by dsimp only [z] at hz; linarith only [hz]) (by dsimp only [f] at hf; linarith only [hf])
    have hp' : x*y ≤ (p-r)^2 := by
      dsimp only [x,y,p,r]
      nlinarith only [sq_nonneg (a*t-d*w)]
    have hq' : z*f ≤ (q-s)^2 := by
      dsimp only [z,f,q,s]
      nlinarith only [sq_nonneg (b*u-c*v)]
    exact opposing hx hy hz hf hp hq hp' hq'
  · have hp : p ≤ r := by
      simpa only [r,p,mul_comm t w] using ordered_product hw ht ha hd
        (by dsimp only [x] at hx; linarith only [hx]) (by dsimp only [y] at hy; linarith only [hy])
    have hq : s ≤ q := by simpa only [q,s,mul_comm u v] using ordered_product hb hc hv hu hz hf
    have hp' : x*y ≤ (p-r)^2 := by
      dsimp only [x,y,p,r]
      nlinarith only [sq_nonneg (a*t-d*w)]
    have hq' : z*f ≤ (q-s)^2 := by
      dsimp only [z,f,q,s]
      nlinarith only [sq_nonneg (b*u-c*v)]
    have h := opposing hz hf hx hy hq hp hq' hp'
    unfold m n at h ⊢
    rw [add_comm z x,add_comm f y,add_comm z y,add_comm f x,max_comm |y+z| |x+f|] at h
    nlinarith only [h]
  · have h := all_nonnegative (neg_nonneg.mpr hx) (neg_nonneg.mpr hy) (neg_nonneg.mpr hz) (neg_nonneg.mpr hf)
    simp only [m,n,neg_mul_neg,← neg_add,abs_neg] at h
    change x*y+z*f ≤ m x y z f*n x y z f at h
    nlinarith only [h, sq_nonneg (p-q), sq_nonneg (r-s)]

/-- The signed quartic bound holds for arbitrary real spin coordinates. -/
theorem quartic (a b c d t u v w : ℝ) :
    phi a b c d t u v w ≤ (|first a b c d t u v w| + |delta a b c d t u v w|)*
      (|second a b c d t u v w| + |delta a b c d t u v w|) := by
  have hp := le_abs_self (a*b*c*d)
  have hq := le_abs_self (t*u*v*w)
  simp only [abs_mul] at hp hq
  have hphi : phi a b c d t u v w ≤ phi |a| |b| |c| |d| |t| |u| |v| |w| := by
    simp only [phi,sq_abs]
    linarith only [hp,hq]
  have h := paired_quartic (abs_nonneg a) (abs_nonneg b) (abs_nonneg c) (abs_nonneg d)
    (abs_nonneg t) (abs_nonneg u) (abs_nonneg v) (abs_nonneg w)
  dsimp only at h
  simp only [sq_abs, m, n] at h
  let L := delta a b c d t u v w
  let A := first a b c d t u v w
  let B := second a b c d t u v w
  rw [show a^2-w^2+(b^2-v^2) = L+A by dsimp [L,A,delta,first]; ring,
    show d^2-t^2+(c^2-u^2) = L-A by dsimp [L,A,delta,first]; ring,
    show a^2-w^2+(c^2-u^2) = L+B by dsimp [L,B,delta,second]; ring,
    show d^2-t^2+(b^2-v^2) = L-B by dsimp [L,B,delta,second]; ring,
    abs_max_add_sub,abs_max_add_sub,add_comm |L| |A|,add_comm |L| |B|] at h
  exact hphi.trans h

end

end OMA.MDO4.CFFQuartic
