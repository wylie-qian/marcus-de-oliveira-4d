import MDO4.PairedMatchingDiscriminant
import MDO4.RankTwoSupport
import MDO4.SpectralCubic

/-! Exact straightening of the 105 eight-point bracket products into the fourteen matching scores. -/
namespace OMA.MDO4.GaleMatchingCoordinates

open scoped BigOperators
open Matrix
open PairedMatchingDiscriminant (bracket)
open RelaxedOrders (permutation)

abbrev Edge := Fin 8 × Fin 8
abbrev Matching := List Edge

private inductive Law where
  | leaf (p : Fin 24)
  | split (a b c d : Fin 8) (plus minus : Fin 105)

-- The matching order and signed coordinates are those of IsoclinicGlobal.bracket_coordinates.
-- Three bits encode a vertex or a coefficient shifted by two, starting with the first.
private def matchingCodes : Fin 105 → ℕ := ![
  0xfac688, 0xf74688, 0xd7c688, 0xfab888, 0xf73888, 0xd7b888, 0xfa3a88, 0xf33a88, 0xd3ba88, 0xf63c88,
  0xf2bc88, 0xb3bc88, 0xd63e88, 0xd2be88, 0xb33e88, 0xfac650, 0xf74650, 0xd7c650, 0xfab850, 0xf73850,
  0xd7b850, 0xfa3a50, 0xf33a50, 0xd3ba50, 0xf63c50, 0xf2bc50, 0xb3bc50, 0xd63e50, 0xd2be50, 0xb33e50,
  0xfac458, 0xf74458, 0xd7c458, 0xfaa858, 0xf72858, 0xd7a858, 0xfa2a58, 0xf32a58, 0xd3aa58, 0xf62c58,
  0xf2ac58, 0xb3ac58, 0xd62e58, 0xd2ae58, 0xb32e58, 0xfab460, 0xf73460, 0xd7b460, 0xfaa660, 0xf72660,
  0xd7a660, 0xf9aa60, 0xef2a60, 0xcfaa60, 0xf5ac60, 0xeeac60, 0xafac60, 0xd5ae60, 0xceae60, 0xaf2e60,
  0xfa3468, 0xf33468, 0xd3b468, 0xfa2668, 0xf32668, 0xd3a668, 0xf9a868, 0xef2868, 0xcfa868, 0xf1ac68,
  0xee2c68, 0x8fac68, 0xd1ae68, 0xce2e68, 0x8f2e68, 0xf63470, 0xf2b470, 0xb3b470, 0xf62670, 0xf2a670,
  0xb3a670, 0xf5a870, 0xeea870, 0xafa870, 0xf1aa70, 0xee2a70, 0x8faa70, 0xb1ae70, 0xae2e70, 0x8eae70,
  0xd63478, 0xd2b478, 0xb33478, 0xd62678, 0xd2a678, 0xb32678, 0xd5a878, 0xcea878, 0xaf2878, 0xd1aa78,
  0xce2a78, 0x8f2a78, 0xb1ac78, 0xae2c78, 0x8eac78
]

private def linearCodes : Fin 105 → ℕ := ![
  0x124924ca48b, 0x126524922d2, 0x1265245a2d9, 0xa4d24cb44b, 0xa4924d348a, 0x1245249a4d1, 0xa4d2493452, 0xa492493492,
  0x124524924d2, 0xa2d24d364a, 0xa2d24cb64b, 0x1249248a493, 0x122924d268a, 0x12292492692, 0x1249245249a, 0x1249a2914d2,
  0x13452299319, 0x1344a49a2d9, 0xa4d24ca492, 0xa4924d2492, 0x1245249a492, 0xa4ca6cb452, 0xa48a4d3492, 0x1245229a4d2,
  0x94d26cb60b, 0x94d24cb64b, 0x124922924d2, 0x1149a49264b, 0x1149249364b, 0x1248a493492, 0x1249a2594d9, 0x132922994d9,
  0x1328a4d2492, 0xa4d2492492, 0xa2d24d2492, 0x122924d2492, 0xa4ca6cb44b, 0xa2c970b64b, 0x122914d2692, 0x94d26cb44b,
  0x94d16cb64b, 0x12491492692, 0x1149a492492, 0x114916cb64b, 0x124896cb64b, 0x124924914d9, 0x1249249149a, 0x12492492453,
  0x124924914d2, 0x124924912da, 0x1249249229a, 0x1249249248b, 0x12492492493, 0x1249249249a, 0x124924922d2, 0x124924924d2,
  0x12492492692, 0x124924922d9, 0x12492493492, 0x1249249364b, 0x1248a6ca492, 0x1248a4d2492, 0x1249229a492, 0x1248a692492,
  0x124896d2492, 0x124914d2492, 0x1249245a492, 0x1249249a492, 0x124924d2492, 0x12491692492, 0x12492692492, 0x12493492492,
  0x124916ca492, 0x1249a492492, 0x1249b25a492, 0x1169268a453, 0x11692492492, 0x1249229a4d1, 0x114d268a453, 0x114d16ca64b,
  0x124914d268a, 0x122d2492492, 0x124d2492492, 0x12692492492, 0x122d16ca64b, 0x124d268a453, 0x1269345229a, 0x124916ca64b,
  0x13492492492, 0x1349325a2d9, 0x1169a452453, 0x1169249344b, 0x1248a4d348a, 0x114da48a453, 0x114d16cb60b, 0x124896d364a,
  0x122d24ca492, 0x1a492492492, 0x1a65245a492, 0x122d16ca652, 0x1a49a45149a, 0x1a65b2192da, 0x12491692652, 0x1b4524594d9,
  0x1b453259319
]

private def laws : Fin 105 → Law := ![
  .split 0 1 4 5 51 66, .split 0 1 4 6 54 81, .split 0 1 4 7 57 96, .split 0 1 6 7 88 103,
  .split 0 1 5 7 73 100, .split 0 1 5 6 70 85, .split 0 1 6 7 89 104, .split 0 1 4 7 58 97,
  .split 0 1 4 6 55 82, .split 0 1 5 7 74 101, .split 0 1 4 7 59 98, .split 0 1 4 5 52 67,
  .split 0 1 5 6 71 86, .split 0 1 4 6 56 83, .split 0 1 4 5 53 68, .split 0 2 4 5 48 63,
  .split 0 2 4 6 49 78, .split 0 2 4 7 50 93, .split 0 2 6 7 83 98, .split 0 2 5 7 68 97,
  .split 0 2 5 6 67 82, .split 0 2 6 7 86 101, .split 0 2 4 7 53 100, .split 0 2 4 6 52 85,
  .split 0 2 5 7 71 104, .split 0 2 4 7 56 103, .split 0 2 4 5 55 70, .split 0 2 5 6 74 89,
  .split 0 2 4 6 59 88, .split 0 2 4 5 58 73, .split 0 3 4 5 45 60, .split 0 3 4 6 46 75,
  .split 0 3 4 7 47 90, .split 0 3 6 7 82 97, .split 0 3 5 7 67 98, .split 0 3 5 6 68 83,
  .split 0 3 6 7 85 100, .split 0 3 4 7 52 101, .split 0 3 4 6 53 86, .split 0 3 5 7 70 103,
  .split 0 3 4 7 55 104, .split 0 3 4 5 56 71, .split 0 3 5 6 73 88, .split 0 3 4 6 58 89,
  .split 0 3 4 5 59 74, .split 1 2 6 7 56 59, .split 1 2 5 7 53 58, .split 1 2 5 6 52 55,
  .split 1 3 6 7 55 58, .split 1 3 5 7 52 59, .split 1 3 5 6 53 56, .split 2 3 6 7 52 53,
  .leaf 0, .leaf 1, .split 2 3 5 7 55 56, .leaf 2,
  .leaf 3, .split 2 3 5 6 58 59, .leaf 4, .leaf 5,
  .split 1 2 6 7 71 74, .split 1 2 4 7 68 73, .split 1 2 4 6 67 70, .split 1 3 6 7 70 73,
  .split 1 3 4 7 67 74, .split 1 3 4 6 68 71, .split 2 3 6 7 67 68, .leaf 6,
  .leaf 7, .split 2 3 4 7 70 71, .leaf 8, .leaf 9,
  .split 2 3 4 6 73 74, .leaf 10, .leaf 11, .split 1 2 5 7 86 89,
  .split 1 2 4 7 83 88, .split 1 2 4 5 82 85, .split 1 3 5 7 85 88, .split 1 3 4 7 82 89,
  .split 1 3 4 5 83 86, .split 2 3 5 7 82 83, .leaf 12, .leaf 13,
  .split 2 3 4 7 85 86, .leaf 14, .leaf 15, .split 2 3 4 5 88 89,
  .leaf 16, .leaf 17, .split 1 2 5 6 101 104, .split 1 2 4 6 98 103,
  .split 1 2 4 5 97 100, .split 1 3 5 6 100 103, .split 1 3 4 6 97 104, .split 1 3 4 5 98 101,
  .split 2 3 5 6 97 98, .leaf 18, .leaf 19, .split 2 3 4 6 100 101,
  .leaf 20, .leaf 21, .split 2 3 4 5 103 104, .leaf 22,
  .leaf 23
]

private def vertex (code i : ℕ) : Fin 8 :=
  ⟨(code >>> (3*i)) % 8, Nat.mod_lt _ (by decide)⟩

/-- The lexicographic recursive ordering of matchings, always pairing the least unused vertex first. -/
def matching (j : Fin 105) : Matching :=
  List.ofFn fun i : Fin 4 => (vertex (matchingCodes j) (2*i.val), vertex (matchingCodes j) (2*i.val+1))

theorem matching_two : matching 2 = [(0,1),(2,3),(4,7),(5,6)] := by decide +kernel

/-- The integral extension matrix from fourteen basis scores to all 105 matchings. -/
def linear (j : Fin 105) (i : Fin 14) : ℤ :=
  (((linearCodes j >>> (3*i.val)) % 8 : ℕ) : ℤ) - 2

def extend {K : Type*} [CommRing K] (x : Fin 14 → K) (j : Fin 105) : K :=
  ∑ i, (linear j i : K) * x i

def bracketProduct {K : Type*} [CommRing K] (P : Fin 8 → Fin 2 → K) (m : Matching) : K :=
  (m.map fun e => bracket P e.1 e.2).prod

private def left (i : Fin 4) : Fin 8 := Fin.castAdd 4 i
private def right (i : Fin 4) : Fin 8 := Fin.natAdd 4 i

private def bipartite (p : Fin 24) : Matching :=
  List.ofFn fun i : Fin 4 => (left i, right (permutation p i))

private def basisVector {K : Type*} [Zero K] [One K] (i : Fin 14) : Fin 14 → K :=
  fun k => if k = i then 1 else 0

private def observed (p : Fin 24) (i : Fin 14) : ℤ :=
  SpectralCubic.interpolate (basisVector i) p

set_option maxHeartbeats 12000000 in
private def interpolation {K : Type*} [CommRing K] (p : Fin 24) : (Fin 14 → K) →ₗ[K] K where
  toFun x := SpectralCubic.interpolate x p
  map_add' x y := by
    fin_cases p <;>
      simp only [SpectralCubic.interpolate, Matrix.cons_val_zero', Matrix.cons_val_succ',
        Pi.add_apply] <;> ring
  map_smul' a x := by
    fin_cases p <;>
      simp only [SpectralCubic.interpolate, Matrix.cons_val_zero', Matrix.cons_val_succ',
        Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

set_option maxHeartbeats 12000000 in
private theorem interpolate_basisVector {K : Type*} [CommRing K] (p : Fin 24) (i : Fin 14) :
    SpectralCubic.interpolate (basisVector (K := K) i) p = (observed p i : K) := by
  fin_cases p <;> simp [observed, basisVector, SpectralCubic.interpolate, Matrix.cons_val,
    apply_ite (fun z : ℤ => (z : K))]

private theorem interpolate_eq_sum {K : Type*} [CommRing K] (x : Fin 14 → K) (p : Fin 24) :
    SpectralCubic.interpolate x p = ∑ i, (observed p i : K) * x i := by
  have hx : (∑ i, x i • basisVector i) = x := by
    ext k
    simp [basisVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  change interpolation p x = _
  conv_lhs => rw [← hx, map_sum]
  simp only [map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change x i * SpectralCubic.interpolate (basisVector i) p = (observed p i : K) * x i
  rw [interpolate_basisVector, mul_comm]

private def level (j : Fin 105) : ℕ :=
  ((matching j).filter fun e => e.1.val < 4 && e.2.val < 4).length

private def rest (j : Fin 105) (a b c d : Fin 8) : Matching :=
  ((matching j).erase (a,b)).erase (c,d)

private def valid (j : Fin 105) : Prop :=
  match laws j with
  | .leaf p => (matching j).Perm (bipartite p) ∧ ∀ i, linear j i = observed p i
  | .split a b c d plus minus =>
    let tail := rest j a b c d
    (matching j).Perm ((a,b)::(c,d)::tail) ∧
    (matching plus).Perm ((a,c)::(b,d)::tail) ∧
    (matching minus).Perm ((a,d)::(b,c)::tail) ∧
    level plus < level j ∧ level minus < level j ∧
    ∀ i, linear j i = linear plus i - linear minus i

private instance (j : Fin 105) : Decidable (valid j) := by
  unfold valid
  split <;> infer_instance

set_option maxRecDepth 32000 in
set_option maxHeartbeats 200000000 in
private theorem valid_table (j : Fin 105) : valid j := by
  fin_cases j <;> decide +kernel

/-- Permuting the oriented edges preserves their bracket product. -/
theorem bracketProduct_perm {K : Type*} [CommRing K] (P : Fin 8 → Fin 2 → K)
    {m n : Matching} (h : m.Perm n) : bracketProduct P m = bracketProduct P n :=
  (h.map fun e : Edge => bracket P e.1 e.2).prod_eq

/-- One Plücker step, with the other factors unchanged. -/
private theorem bracketProduct_split {K : Type*} [CommRing K] (P : Fin 8 → Fin 2 → K)
    (a b c d : Fin 8) (tail : Matching) :
    bracketProduct P ((a,b)::(c,d)::tail) =
      bracketProduct P ((a,c)::(b,d)::tail) - bracketProduct P ((a,d)::(b,c)::tail) := by
  have h : bracket P a b * bracket P c d =
      bracket P a c * bracket P b d - bracket P a d * bracket P b c := by
    unfold bracket
    ring
  simp only [bracketProduct, List.map_cons, List.prod_cons, ← mul_assoc, h, sub_mul]

private theorem bracketProduct_eq_extend {K : Type*} [CommRing K]
    (P : Fin 8 → Fin 2 → K) (x : Fin 14 → K)
    (hLeaf : ∀ p, bracketProduct P (bipartite p) = SpectralCubic.interpolate x p)
    (j : Fin 105) : bracketProduct P (matching j) = extend x j := by
  suffices aux : ∀ n (r : Fin 105), level r = n → bracketProduct P (matching r) = extend x r from
    aux (level j) j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r hlevel
    have hr := valid_table r
    cases hlaw : laws r with
    | leaf p =>
      rw [valid, hlaw] at hr
      rw [bracketProduct_perm P hr.1, hLeaf, interpolate_eq_sum]
      simp only [extend, hr.2]
    | split a b c d plus minus =>
      rw [valid, hlaw] at hr
      obtain ⟨hm, hp, hn, hplus, hminus, hcoeff⟩ := hr
      rw [bracketProduct_perm P hm, bracketProduct_split, ← bracketProduct_perm P hp,
        ← bracketProduct_perm P hn, ih _ (hlevel ▸ hplus) plus rfl, ih _ (hlevel ▸ hminus) minus rfl]
      simp only [extend, hcoeff, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

private def factorPoints (L : Matrix (Fin 4) (Fin 2) ℂ) (R : Matrix (Fin 2) (Fin 4) ℂ) :
    Fin 8 → Fin 2 → ℂ :=
  Fin.append L (fun j => ![-R 1 j,R 0 j])

private theorem factorPoints_bracket (L : Matrix (Fin 4) (Fin 2) ℂ)
    (R : Matrix (Fin 2) (Fin 4) ℂ) (i j : Fin 4) :
    bracket (factorPoints L R) (left i) (right j) = (L*R) i j := by
  have hleft : factorPoints L R (left i) = L i :=
    Fin.append_left (n := 4) L (fun j => ![-R 1 j,R 0 j]) i
  have hright : factorPoints L R (right j) = ![-R 1 j,R 0 j] :=
    Fin.append_right (m := 4) L (fun j => ![-R 1 j,R 0 j]) j
  rw [bracket, hleft, hright]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- One common complex binary point array realizes all 105 extensions of the basis scores. -/
theorem exists_bracket_products_complex (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2) :
    ∃ P : Fin 8 → Fin 2 → ℂ, ∀ j, bracketProduct P (matching j) = extend (SpectralCubic.coordinates A) j := by
  obtain ⟨L,R,rfl⟩ := RankTwoSupport.exists_two_factors A hA
  refine ⟨factorPoints L R, bracketProduct_eq_extend _ _ ?_⟩
  intro p
  rw [SpectralCubic.interpolate_coordinates_of_rank_le_two _ hA]
  simp [bracketProduct, bipartite, factorPoints_bracket, SpectralCubic.products, Fin.prod_univ_four,
    mul_assoc]

theorem extend_re (x : Fin 14 → ℂ) (j : Fin 105) :
    (extend x j).re = extend (fun i => (x i).re) j := by
  simp only [extend, Complex.re_sum, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    zero_mul, sub_zero]

/-- Extending real basis scores gives the real parts of all brackets of the same eight binary points. -/
theorem exists_bracket_products (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2) :
    ∃ P : Fin 8 → Fin 2 → ℂ, ∀ j,
      (bracketProduct P (matching j)).re = extend (fun i => (SpectralCubic.coordinates A i).re) j := by
  obtain ⟨P, hP⟩ := exists_bracket_products_complex A hA
  exact ⟨P, fun j => by rw [hP, extend_re]⟩

end OMA.MDO4.GaleMatchingCoordinates
