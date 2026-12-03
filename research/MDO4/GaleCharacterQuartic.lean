import MDO4.GaleIndexedQuartic

/-! Walsh transforms of the eight orbits of signed discriminants. -/
namespace OMA.MDO4.GaleCharacterQuartic

open scoped BigOperators Matrix
open GaleIndexedQuartic (termSign termIndices indexedQuartic rectangleValues)

private def masks : Fin 16 → ℕ := ![
  0, 0xaaaa, 0xcccc, 0x6666, 0xf0f0, 0x5a5a, 0x3c3c, 0x9696,
  0xff00, 0x55aa, 0x33cc, 0x9966, 0xff0, 0xa55a, 0xc33c, 0x6996]

def character (c g : Fin 16) : ℤ := if (masks c).testBit g then -1 else 1

private theorem orthogonality (i j : Fin 16) :
    (∑ c, character c i * character c j) = if i = j then 16 else 0 := by
  revert i j
  decide +kernel

variable {R : Type*} [CommRing R]

def transform (a : Fin 16 → R) (c : Fin 16) : R := ∑ g, (character c g : R)*a g

/-- The unnormalized Walsh transform preserves the scalar product up to its order. -/
theorem transform_product (a b : Fin 16 → R) :
    (∑ c, transform a c * transform b c) = 16 * ∑ g, a g*b g := by
  calc
    _ = ∑ c, ∑ i, ∑ j, (↑(character c i * character c j) : R)*(a i*b j) := by
      simp only [transform, Finset.sum_mul]
      simp only [Finset.mul_sum, Int.cast_mul]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ i, ∑ j, (↑(∑ c, character c i * character c j) : R)*(a i*b j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Int.cast_sum, Finset.sum_mul]
    _ = _ := by simp [orthogonality, Finset.mul_sum]

-- Each ten-bit digit records the original signed row, the permutation of
-- its three products and their common orientation under one translation.
private def sampleCodes : Fin 8 → ℕ := ![
  0x2f499474f9474f92f4992d090450f0450f02d090, 0xb80a17c3b17c3b0b80a09401158321583209401,
  0x2e896468f62dc9345cf3468f62e89645cf32dc93, 0xac07170380a00416435170380ac07164350a004,
  0x294b144505415112c4a5270a8420fc3f1082a09c, 0x582214c4711c5308816034191283e0f84a0640d,
  0x288ae4390227cab42cff4090e2b8a23fd0b2ac9f, 0x4c1f140440401c134411105007c131044d07010]

private def code (o : Fin 8) (g : Fin 16) := ((sampleCodes o) >>> (10*g.val)) % 1024
private def row (o : Fin 8) (g : Fin 16) : Fin 48 := ⟨code o g % 48, Nat.mod_lt _ (by decide)⟩
private def order (o : Fin 8) (g : Fin 16) : Fin 6 := ⟨code o g / 48 % 6, Nat.mod_lt _ (by decide)⟩
private def flipped (o : Fin 8) (g : Fin 16) : Bool := 288 ≤ code o g
private def permute : Fin 6 → Fin 3 → Fin 3 :=
  ![![0,1,2], ![0,2,1], ![1,0,2], ![1,2,0], ![2,0,1], ![2,1,0]]

/-- The size and common discriminant sign of each orbit of rectangles. -/
def size : Fin 8 → ℤ := ![4,8,4,8,4,8,4,8]
def direction : Fin 8 → ℤ := ![1,1,-1,-1,-1,-1,1,1]

private theorem sample_direction (o : Fin 8) (g : Fin 16) :
    termSign (row o g) = direction o := by
  revert o g
  decide +kernel

private def indicator (o : Fin 8) (g : Fin 16) (r : Fin 48) : ℤ :=
  if row o g = r then 1 else 0

private theorem multiplicity (r : Fin 48) :
    (∑ o, ∑ g, size o * indicator o g r) = 16 := by
  revert r
  decide +kernel

private theorem orbit_sum (f : Fin 48 → R) :
    (∑ o, (size o : R)*∑ g, f (row o g)) = 16*∑ r, f r := by
  have insert (o : Fin 8) (g : Fin 16) :
      (size o : R)*f (row o g) = ∑ r, (↑(size o*indicator o g r) : R)*f r := by
    simp [indicator]
  calc
    _ = ∑ o, ∑ g, ∑ r, (↑(size o*indicator o g r) : R)*f r := by
      simp only [Finset.mul_sum, insert]
    _ = ∑ r, (↑(∑ o, ∑ g, size o*indicator o g r) : R)*f r := by
      simp only [Int.cast_sum, Finset.sum_mul]
      conv_lhs =>
        enter [2, o]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = _ := by simp [multiplicity, Finset.mul_sum]

def pairProduct (v : Fin 35 → R) (r : Fin 48) (j : Fin 3) : R :=
  v (termIndices r (![0,2,4] j))*v (termIndices r (![1,3,5] j))

/-- The three oriented rectangle products in a translated orbit representative. -/
def sample (v : Fin 35 → R) (o : Fin 8) (g : Fin 16) (j : Fin 3) : R :=
  let z := pairProduct v (row o g) (permute (order o g) j)
  if flipped o g then -z else z

def disc (z : Fin 3 → R) : R := (z 0-z 1-z 2)^2-4*z 1*z 2

private theorem permute_disc (z : Fin 3 → R) (i : Fin 6) :
    disc (fun j => z (permute i j)) = disc z := by
  fin_cases i <;> simp [disc, permute] <;> ring

private theorem sample_disc (v : Fin 35 → R) (o : Fin 8) (g : Fin 16) :
    disc (sample v o g) = disc (pairProduct v (row o g)) := by
  rw [← permute_disc (pairProduct v (row o g)) (order o g)]
  cases h : flipped o g <;> simp [sample, h, disc]
  ring

def component (v : Fin 35 → R) (o : Fin 8) (c : Fin 16) (j : Fin 3) : R :=
  transform (fun g => sample v o g j) c

private theorem transform_disc (f : Fin 16 → Fin 3 → R) :
    (∑ c, disc (fun j => transform (fun g => f g j) c)) = 16*∑ g, disc (f g) := by
  have diff (c : Fin 16) :
      transform (fun g => f g 0-f g 1-f g 2) c =
        transform (fun g => f g 0) c-transform (fun g => f g 1) c-transform (fun g => f g 2) c := by
    simp only [transform, mul_sub, Finset.sum_sub_distrib]
  simp only [disc, ← diff, pow_two]
  simp_rw [show ∀ (a b : R), 4*a*b = 4*(a*b) from fun _ _ => by ring]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, transform_product, transform_product]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- The original indexed quartic is the sum of eight Walsh-projected discriminants.
The factor 256 clears both normalizations over the sixteen signs. -/
theorem indexedQuartic_components (x : Fin 14 → R) :
    256*indexedQuartic x =
      ∑ o, (↑(size o*direction o) : R)*∑ c, disc (component (rectangleValues x) o c) := by
  let v := rectangleValues x
  let f := fun r => (termSign r : R)*disc (pairProduct v r)
  have hx : indexedQuartic x = ∑ r, f r := rfl
  rw [hx]
  calc
    _ = 16*(16*∑ r, f r) := by ring
    _ = 16*∑ o, (size o : R)*∑ g, f (row o g) := by rw [orbit_sum]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      change 16*((size o : R)*∑ g, (termSign (row o g) : R)*disc (pairProduct v (row o g))) =
        (↑(size o*direction o) : R)*∑ c, disc (fun j => transform (fun g => sample v o g j) c)
      simp only [transform_disc, sample_disc, sample_direction, Int.cast_mul, ← Finset.mul_sum]
      ring

end OMA.MDO4.GaleCharacterQuartic
