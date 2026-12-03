import MDO4.GaleMatchingCoordinates
import MDO4.MatchingDetCertificate

/-! The signed sum over the 105 bracket matchings gives the matching cubic and its polar form. -/
namespace OMA.MDO4.GaleCubicSum

open scoped BigOperators Matrix
open Matrix SpectralCubic
open GaleMatchingCoordinates (matching linear extend)

private def inversions : List (Fin 8) → ℕ
  | [] => 0
  | a :: s => s.countP (fun b => decide (b < a)) + inversions s

/-- The sign of the permutation obtained by reading the four matching edges in order. -/
def matchingSign (m : Fin 105) : ℤ :=
  if inversions ((matching m).flatMap fun (a,b) => [a,b]) % 2 = 0 then 1 else -1

-- One sign bit followed by fourteen three-bit coefficients, each shifted by two.
private def rowCodes : Array ℕ := #[
  0x24924994916, 0x24ca49245a5, 0x24ca48b45b2, 0x149a4996897, 0x149249a6914, 0x248a49349a3, 0x149a49268a4,
  0x14924926925, 0x248a49249a4, 0x145a49a6c95, 0x145a4996c96, 0x24924914927, 0x245249a4d14, 0x24524924d25,
  0x249248a4934, 0x249345229a5, 0x268a4532632, 0x268949345b3, 0x149a4994924, 0x149249a4925, 0x248a4934924,
  0x14994d968a5, 0x149149a6924, 0x248a45349a5, 0x129a4d96c16, 0x129a4996c97, 0x249245249a4, 0x22934924c97,
  0x22924926c96, 0x24914926925, 0x249344b29b2, 0x265245329b3, 0x265149a4924, 0x149a4924925, 0x145a49a4924,
  0x245249a4925, 0x14994d96896, 0x14592e16c97, 0x245229a4d24, 0x129a4d96897, 0x129a2d96c96, 0x24922924d25,
  0x22934924924, 0x22922d96c97, 0x24912d96c96, 0x249249229b3, 0x24924922934, 0x249249248a7, 0x249249229a4,
  0x249249225b5, 0x24924924534, 0x24924924917, 0x24924924926, 0x24924924935, 0x249249245a4, 0x249249249a5,
  0x24924924d24, 0x249249245b3, 0x24924926924, 0x24924926c97, 0x24914d94924, 0x249149a4925, 0x24924534924,
  0x24914d24925, 0x24912da4924, 0x249229a4925, 0x249248b4924, 0x24924934925, 0x249249a4924, 0x24922d24925,
  0x24924d24924, 0x24926924925, 0x24922d94924, 0x24934924925, 0x249364b4924, 0x22d24d148a7, 0x22d24924924,
  0x249245349a3, 0x229a4d148a6, 0x229a2d94c97, 0x249229a4d14, 0x245a4924925, 0x249a4924924, 0x24d24924925,
  0x245a2d94c96, 0x249a4d148a7, 0x24d268a4534, 0x24922d94c97, 0x26924924924, 0x269264b45b3, 0x22d348a48a6,
  0x22d24926897, 0x249149a6914, 0x229b49148a7, 0x229a2d96c16, 0x24912da6c95, 0x245a4994924, 0x34924924925,
  0x34ca48b4924, 0x245a2d94ca5, 0x349348a2934, 0x34cb64325b5, 0x24922d24ca4, 0x368a48b29b3, 0x368a64b2632
]

private def code (m : Fin 105) : ℕ := rowCodes[m.val]?.getD 0

private def codeSign (m : Fin 105) : ℤ := if (code m).testBit 0 then -1 else 1

private def codeLinear (m : Fin 105) (i : Fin 14) : ℤ :=
  (((code m >>> (1+3*i.val)) % 8 : ℕ) : ℤ) - 2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem codeSign_eq (m : Fin 105) : codeSign m = matchingSign m := by
  revert m
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem codeLinear_eq (m : Fin 105) (i : Fin 14) : codeLinear m i = linear m i := by
  revert i
  fin_cases m <;> decide +kernel

private def basis {R : Type*} [Zero R] [One R] (i : Fin 14) : Fin 14 → R := Pi.single i 1

private def coefficient (i j k : Fin 14) : ℤ :=
  SpectralMatching.hessian (basis j) i k

private def signedCoefficient (i j k : Fin 14) : ℤ :=
  ∑ m, matchingSign m * linear m i * linear m j * linear m k

private def checkedCoefficient (i j k : Fin 14) : ℤ :=
  ((List.finRange 105).map fun m => codeSign m * codeLinear m i * codeLinear m j * codeLinear m k).sum

private theorem checkedCoefficient_eq (i j k : Fin 14) :
    checkedCoefficient i j k = signedCoefficient i j k := by
  simp only [checkedCoefficient, signedCoefficient, codeSign_eq, codeLinear_eq,
    ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 170000000 in
private theorem coefficients_sorted (i j k : Fin 14) (hij : i ≤ j) (hjk : j ≤ k) :
    coefficient i j k = checkedCoefficient i j k := by
  revert j k
  fin_cases i <;> decide +kernel

private theorem polar_basis (i j k : Fin 14) :
    polar (basis i : Fin 14 → ℤ) (basis j) (basis k) = coefficient i j k := by
  simp only [polar, basis, single_dotProduct, Matrix.mulVec, dotProduct_single, one_mul,
    mul_one, coefficient]

private theorem coefficient_swap_left (i j k : Fin 14) : coefficient i j k = coefficient j i k := by
  simp only [← polar_basis]
  rw [polar_exchange_outer (basis i) (basis j) (basis k),
    polar_exchange_last (basis k) (basis j) (basis i),
    polar_exchange_outer (basis k) (basis i) (basis j)]

private theorem coefficient_swap_last (i j k : Fin 14) : coefficient i j k = coefficient i k j := by
  simp only [← polar_basis]
  exact polar_exchange_last _ _ _

private theorem signedCoefficient_swap_left (i j k : Fin 14) :
    signedCoefficient i j k = signedCoefficient j i k := by
  unfold signedCoefficient
  exact Finset.sum_congr rfl fun m _ => by ring

private theorem signedCoefficient_swap_last (i j k : Fin 14) :
    signedCoefficient i j k = signedCoefficient i k j := by
  unfold signedCoefficient
  exact Finset.sum_congr rfl fun m _ => by ring

private theorem coefficient_eq (i j k : Fin 14) : coefficient i j k = signedCoefficient i j k := by
  have sorted (a b c : Fin 14) (hab : a ≤ b) (hbc : b ≤ c) :
      coefficient a b c = signedCoefficient a b c :=
    (coefficients_sorted a b c hab hbc).trans (checkedCoefficient_eq a b c)
  rcases le_total i j with hij | hji
  · rcases le_total j k with hjk | hkj
    · exact sorted i j k hij hjk
    · rw [coefficient_swap_last i j k, signedCoefficient_swap_last i j k]
      rcases le_total i k with hik | hki
      · exact sorted i k j hik hkj
      · rw [coefficient_swap_left i k j, signedCoefficient_swap_left i k j]
        exact sorted k i j hki hij
  · rw [coefficient_swap_left i j k, signedCoefficient_swap_left i j k]
    rcases le_total i k with hik | hki
    · exact sorted j i k hji hik
    · rw [coefficient_swap_last j i k, signedCoefficient_swap_last j i k]
      rcases le_total j k with hjk | hkj
      · exact sorted j k i hjk hki
      · rw [coefficient_swap_left j k i, signedCoefficient_swap_left j k i]
        exact sorted k j i hkj hji

private theorem sum_basis {R : Type*} [CommRing R] (x : Fin 14 → R) :
    (∑ i, x i • basis i) = x := by
  funext j
  simp [basis, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite]

private theorem cast_coefficient {R : Type*} [CommRing R] (i j k : Fin 14) :
    (coefficient i j k : R) = SpectralMatching.hessian (basis j) i k := by
  have hbase : (Int.castRingHom R) ∘ (basis j : Fin 14 → ℤ) = (basis j : Fin 14 → R) := by
    funext a
    by_cases h : a = j <;> simp [basis, h]
  have h := MatchingDetCertificate.map_hessian (Int.castRingHom R) (basis j)
  rw [hbase] at h
  exact congrFun (congrFun h i) k

private theorem hessian_entry_eq_sum {R : Type*} [CommRing R] (x : Fin 14 → R) (i k : Fin 14) :
    SpectralMatching.hessian x i k = ∑ j, (coefficient i j k : R) * x j := by
  let T : (Fin 14 → R) →ₗ[R] Matrix (Fin 14) (Fin 14) R :=
    ⟨⟨SpectralMatching.hessian, hessian_add⟩, hessian_smul⟩
  have h : SpectralMatching.hessian x = ∑ j, x j • SpectralMatching.hessian (basis j) := by
    calc
      _ = T (∑ j, x j • basis j) := congrArg T (sum_basis x).symm
      _ = _ := by simp only [map_sum, map_smul]; rfl
  rw [h, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [cast_coefficient, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- Each Hessian entry is the signed sum of the matching values times two matching coefficients. -/
theorem hessian_eq_signed_matching {R : Type*} [CommRing R] (x : Fin 14 → R) (i k : Fin 14) :
    SpectralMatching.hessian x i k =
      ∑ m, (matchingSign m : R) * (linear m i : R) * extend x m * (linear m k : R) := by
  rw [hessian_entry_eq_sum]
  calc
    _ = ∑ j : Fin 14, ∑ m : Fin 105,
        (↑(matchingSign m * linear m i * linear m j * linear m k) : R) * x j := by
      simp only [coefficient_eq, signedCoefficient, Int.cast_sum, Finset.sum_mul]
    _ = ∑ m : Fin 105, ∑ j : Fin 14,
        (↑(matchingSign m * linear m i * linear m j * linear m k) : R) * x j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m _
      simp only [extend, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring

/-- The signed matching sum represents the polarized cubic over every commutative ring. -/
theorem polar_eq_signed_matching {R : Type*} [CommRing R] (u v w : Fin 14 → R) :
    polar u v w = ∑ m, (matchingSign m : R) * extend u m * extend v m * extend w m := by
  let term (i k : Fin 14) (m : Fin 105) :=
    u i * ((matchingSign m : R) * (linear m i : R) * extend v m * (linear m k : R) * w k)
  calc
    _ = ∑ i, ∑ k, ∑ m, term i k m := by
      simp only [polar, dotProduct, Matrix.mulVec, hessian_eq_signed_matching,
        Finset.sum_mul, Finset.mul_sum, term]
    _ = ∑ i, ∑ m, ∑ k, term i k m := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ m, ∑ i, ∑ k, term i k m := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m _
      let a (i : Fin 14) := (linear m i : R) * u i
      let b (k : Fin 14) := (linear m k : R) * w k
      let c := (matchingSign m : R) * extend v m
      have ht (i k) : term i k m = c * (a i * b k) := by
        simp only [term, a, b, c]
        ring
      have hprod : (∑ i, a i) * (∑ k, b k) = ∑ i, ∑ k, a i * b k := by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
      calc
        _ = c * (∑ i, ∑ k, a i * b k) := by simp only [ht, Finset.mul_sum]
        _ = _ := by
          rw [← hprod]
          change ((matchingSign m : R) * extend v m) * (extend u m * extend w m) = _
          ring

/-- The cubic is the signed sum of cubes of all 105 extended matching coordinates. -/
theorem cubic_eq_signed_matching {R : Type*} [CommRing R] (x : Fin 14 → R) :
    cubic x = ∑ m, (matchingSign m : R) * (extend x m)^3 := by
  rw [cubic, polar_eq_signed_matching]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- The Hessian at the constant score is the weighted signed sum of squares. -/
theorem quadratic_eq_signed_matching {R : Type*} [CommRing R] (x : Fin 14 → R) :
    quadratic x = ∑ m, (matchingSign m : R) * extend ones m * (extend x m)^2 := by
  rw [quadratic, polar_eq_signed_matching]
  exact Finset.sum_congr rfl fun m _ => by ring

end OMA.MDO4.GaleCubicSum
