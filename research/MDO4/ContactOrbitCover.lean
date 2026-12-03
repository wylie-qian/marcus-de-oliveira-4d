import MDO4.ContactOrbitData
import Mathlib.Combinatorics.Colex

/-! Exact finite coverage of the thirteen-axis support orbits. -/

namespace OMA.MDO4.ContactOrbitCover

open ContactOrbitData
open scoped BigOperators

private abbrev Mask := Fin 8192

private def reverseVal : Fin 13 ↪ ℕ :=
  Fin.revPerm.toEmbedding.trans Fin.valEmbedding

/-- Encode a support with the smallest axis at the highest bit. -/
def mask (S : Finset (Fin 13)) : ℕ :=
  ∑ j ∈ S.map reverseVal, 2 ^ j

private theorem mask_lt (S : Finset (Fin 13)) : mask S < 8192 := by
  have h : S.map reverseVal ⊆ Finset.range 13 := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_range.mpr i.rev.isLt
  calc
    mask S ≤ ∑ j ∈ Finset.range 13, 2 ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)
    _ < 8192 := by decide +kernel

private theorem mask_injective : Function.Injective mask := by
  intro S T h
  apply Finset.map_injective reverseVal
  exact (Finset.geomSum_injective (by decide : 2 ≤ 2)) h

private theorem bit_lt (m : Mask) (j : ℕ) (hj : j ∈ m.val.bitIndices.toFinset) : j < 13 := by
  have h₁ := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hj)
  by_contra! h₂
  have h₃ := Nat.pow_le_pow_right (by decide : 0 < 2) h₂
  exact (not_le_of_gt m.isLt) (h₃.trans h₁)

private def decode (m : Mask) : Finset (Fin 13) :=
  (m.val.bitIndices.toFinset.attachFin (bit_lt m)).map Fin.revPerm.toEmbedding

private theorem decode_bits (m : Mask) :
    (decode m).map reverseVal = m.val.bitIndices.toFinset := by
  rw [decode, Finset.map_map]
  have h : Fin.revPerm.toEmbedding.trans reverseVal = Fin.valEmbedding := by
    ext i
    exact congrArg Fin.val (Fin.rev_rev i)
  rw [h, Finset.map_valEmbedding_attachFin]

private theorem mask_decode (m : Mask) : mask (decode m) = m.val := by
  simp only [mask, decode_bits, Finset.sum_toFinset_bitIndices_two_pow]

private def decodeEmbedding : Mask ↪ Finset (Fin 13) :=
  ⟨decode, fun _ _ h => Fin.ext (by simpa only [mask_decode] using congrArg mask h)⟩

private def moved (r : Fin 24) (m : Mask) : ℕ :=
  (m.val.bitIndices.map (fun j => 2 ^ ((axisTable r (Fin.ofNat 13 j).rev).rev : ℕ))).sum

private theorem moved_eq (r : Fin 24) (m : Mask) :
    moved r m = mask ((decode m).map (axis r).toEmbedding) := by
  let f (j : ℕ) := 2 ^ ((axisTable r (Fin.ofNat 13 j).rev).rev : ℕ)
  calc
    moved r m = ∑ j ∈ m.val.bitIndices.toFinset, f j :=
      (List.sum_toFinset f m.val.bitIndices_nodup).symm
    _ = ∑ j ∈ m.val.bitIndices.toFinset.attachFin (bit_lt m), f (j : ℕ) := by
      conv_lhs => rw [← Finset.map_valEmbedding_attachFin (bit_lt m), Finset.sum_map]
      rfl
    _ = _ := by
      simp only [mask, decode, Finset.map_map, Finset.sum_map]
      apply Finset.sum_congr rfl
      intro j _
      have hj : Fin.ofNat 13 (j : ℕ) = j := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt j.isLt
      simp only [f, hj]
      rfl

/-- A larger mask is the support whose membership first differs by including
the smaller axis. On equal-cardinality supports this reverses the
lexicographic order on their increasing lists. -/
theorem mask_lt_iff_first_difference (S T : Finset (Fin 13)) :
    mask S < mask T ↔ ∃ i ∈ T, i ∉ S ∧ ∀ j < i, (j ∈ S ↔ j ∈ T) := by
  rw [mask, mask, Finset.geomSum_lt_geomSum_iff_toColex_lt_toColex (by decide),
    Finset.Colex.lt_iff_exists_filter_lt]
  have horder (i j : Fin 13) : reverseVal i < reverseVal j ↔ j < i := Fin.rev_lt_rev
  constructor
  · rintro ⟨a, ha, he⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp (Finset.mem_sdiff.mp ha).1
    have hn : i ∉ S := fun hiS => (Finset.mem_sdiff.mp ha).2 (Finset.mem_map_of_mem _ hiS)
    refine ⟨i, hi, hn, fun j hj => ?_⟩
    have h := Finset.ext_iff.mp he (reverseVal j)
    simpa only [Finset.mem_filter, Finset.mem_map', horder, hj, and_true] using h
  · rintro ⟨i, hi, hn, h⟩
    refine ⟨reverseVal i, Finset.mem_sdiff.mpr ⟨Finset.mem_map_of_mem _ hi, ?_⟩, ?_⟩
    · simpa only [Finset.mem_map'] using hn
    · ext a
      by_cases ha : a ∈ S.map reverseVal ∨ a ∈ T.map reverseVal
      · have hra : a ∈ Set.range reverseVal := by
          rcases ha with ha | ha <;> obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ha <;>
            exact ⟨j, rfl⟩
        obtain ⟨j, rfl⟩ := hra
        simp only [Finset.mem_filter, Finset.mem_map', horder]
        by_cases hj : j < i
        · simpa only [hj, and_true] using h j hj
        · simp [hj]
      · simp only [not_or] at ha
        simp [ha.1, ha.2]

-- Sorted by cardinality, then by the increasing lexicographic axis tuples.
private def representativeRows : List (List Mask) :=
  [[0],
   [4096, 512, 32],
   [6144, 4608, 4128, 4104, 768, 544, 528, 48, 40],
   [7168, 6656, 6176, 6152, 4864, 4736, 4640, 4624, 4616, 4612, 4144, 4136, 4130, 4108,
     896, 800, 776, 772, 560, 552, 548, 532, 56, 42, 41],
   [7680, 7200, 6912, 6720, 6688, 6672, 6664, 6660, 6192, 6184, 6156, 6154, 4992, 4896,
     4872, 4868, 4768, 4744, 4738, 4737, 4656, 4648, 4644, 4642, 4641, 4632, 4628, 4625,
     4620, 4152, 4146, 4140, 4138, 4137, 960, 928, 912, 816, 808, 804, 802, 801,
     780, 568, 564, 554, 553, 549, 533, 60, 58],
   [7936, 7712, 7696, 7216, 7208, 7040, 6944, 6920, 6916, 6914, 6752, 6736, 6728, 6704,
     6696, 6692, 6680, 6676, 6668, 6666, 6665, 6661, 6200, 6188, 6186, 6185, 6158, 5056,
     5024, 5008, 5000, 4996, 4912, 4904, 4900, 4898, 4897, 4876, 4784, 4776, 4772, 4770,
     4769, 4748, 4746, 4745, 4739, 4664, 4660, 4658, 4657, 4652, 4650, 4649, 4646, 4645,
     4636, 4633, 4629, 4156, 4154, 4147, 4142, 992, 944, 936, 932, 920, 824, 820,
     818, 812, 810, 809, 806, 805, 572, 570, 569, 565, 62],
   [8064, 7968, 7944, 7940, 7728, 7720, 7716, 7700, 7224, 7210, 7209, 7104, 7072, 7056,
     7048, 7044, 6960, 6952, 6948, 6946, 6945, 6924, 6922, 6918, 6915, 6768, 6760, 6744,
     6732, 6730, 6729, 6712, 6708, 6700, 6698, 6697, 6693, 6684, 6682, 6681, 6677, 6670,
     6669, 6204, 6202, 6190, 6159, 5088, 5064, 5040, 5032, 5028, 5026, 5025, 5016, 5012,
     5010, 5004, 4920, 4916, 4914, 4908, 4906, 4905, 4902, 4901, 4792, 4786, 4785, 4780,
     4778, 4777, 4774, 4773, 4771, 4750, 4749, 4747, 4668, 4666, 4665, 4662, 4661, 4659,
     4654, 4653, 4637, 4158, 4155, 1008, 1000, 952, 948, 938, 937, 933, 922, 828,
     826, 822, 819, 814, 813, 574, 573, 63],
   [8128, 8096, 8080, 7984, 7976, 7972, 7970, 7969, 7948, 7736, 7732, 7722, 7721, 7717,
     7701, 7228, 7226, 7136, 7112, 7088, 7080, 7076, 7064, 7060, 7052, 7050, 7049, 7045,
     6968, 6964, 6962, 6956, 6954, 6953, 6950, 6949, 6947, 6926, 6923, 6919, 6776, 6764,
     6762, 6761, 6748, 6746, 6745, 6734, 6716, 6714, 6713, 6709, 6702, 6701, 6686, 6685,
     6671, 6206, 6191, 5104, 5096, 5090, 5068, 5048, 5044, 5042, 5041, 5036, 5034, 5033,
     5030, 5029, 5020, 5018, 5014, 4924, 4922, 4918, 4915, 4910, 4909, 4796, 4794, 4793,
     4787, 4782, 4781, 4779, 4775, 4751, 4670, 4669, 4667, 4663, 4159, 1016, 1002, 1001,
     956, 954, 953, 949, 830, 827, 823, 575],
   [8160, 8112, 8104, 8100, 8088, 7992, 7988, 7986, 7980, 7978, 7977, 7974, 7973, 7740,
     7738, 7737, 7733, 7230, 7152, 7144, 7116, 7114, 7096, 7092, 7084, 7082, 7081, 7077,
     7068, 7066, 7065, 7061, 7054, 7053, 6972, 6970, 6966, 6963, 6958, 6957, 6955, 6951,
     6927, 6780, 6778, 6777, 6766, 6750, 6735, 6718, 6717, 6703, 6687, 6207, 5112, 5106,
     5100, 5098, 5097, 5052, 5050, 5049, 5046, 5045, 5043, 5038, 5037, 5022, 4926, 4923,
     4919, 4798, 4797, 4795, 4783, 4671, 1020, 1018, 958, 957, 831],
   [8176, 8168, 8120, 8116, 8106, 8105, 8101, 8090, 7996, 7994, 7990, 7987, 7982, 7981,
     7742, 7741, 7231, 7160, 7148, 7146, 7145, 7118, 7100, 7098, 7097, 7093, 7086, 7085,
     7070, 7069, 7055, 6974, 6971, 6967, 6959, 6782, 6767, 6751, 6719, 5116, 5114, 5107,
     5102, 5054, 5053, 5051, 5047, 4927, 4799, 1022, 959],
   [8184, 8170, 8169, 8124, 8122, 8121, 8117, 7998, 7995, 7991, 7743, 7164, 7162, 7150,
     7119, 7102, 7101, 7087, 7071, 6975, 6783, 5118, 5115, 5055, 1023],
   [8188, 8186, 8126, 8125, 7999, 7166, 7151, 7103, 5119],
   [8190, 8127, 7167],
   [8191]]

private def representativeMasks : List Mask := representativeRows.flatten

/-- The fixed list of canonical support representatives. -/
def representatives : Finset (Finset (Fin 13)) :=
  representativeMasks.toFinset.map decodeEmbedding

/-- Check an integer mask against the canonical list without decoding all its entries. -/
def listedMask (n : ℕ) : Bool := representativeMasks.any fun m => m.val == n

theorem mem_representatives_of_listedMask {S : Finset (Fin 13)} (h : listedMask (mask S) = true) :
    S ∈ representatives := by
  obtain ⟨m, hm, hv⟩ := List.any_eq_true.mp h
  exact Finset.mem_map.mpr ⟨m, List.mem_toFinset.mpr hm,
    mask_injective ((mask_decode m).trans (of_decide_eq_true (by simpa using hv)))⟩

/-- Representatives with exactly `k` positive axes. -/
def representativesOfSize (k : ℕ) : Finset (Finset (Fin 13)) :=
  representatives.filter fun S => S.card = k

/-- Representatives with at most `k` positive axes. -/
def representativesUpTo (k : ℕ) : Finset (Finset (Fin 13)) :=
  representatives.filter fun S => S.card ≤ k

private theorem testBit_foldl {α : Type} (f : α → ℕ) (xs : List α) (a i : ℕ) :
    (xs.foldl (fun t x => t ||| f x) a).testBit i = true ↔
      a.testBit i = true ∨ ∃ x ∈ xs, (f x).testBit i = true := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_lor, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((ha | hx) | ⟨y, hy, hb⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨x, Or.inl rfl, hx⟩
      · exact Or.inr ⟨y, Or.inr hy, hb⟩
    · rintro (ha | ⟨y, (rfl | hy), hb⟩)
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr hb)
      · exact Or.inr ⟨y, hy, hb⟩

private def orbitBits (m : Mask) : ℕ :=
  (List.finRange 24).foldl (fun v r => v ||| (1 <<< moved r m)) 0

private def coveredBits : ℕ :=
  representativeMasks.foldl (fun v m => v ||| orbitBits m) 0

private theorem bit_orbitBits (m : Mask) (i : ℕ) :
    (orbitBits m).testBit i = true ↔ ∃ r : Fin 24, moved r m = i := by
  rw [orbitBits, testBit_foldl]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_finRange, true_and,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]

private theorem bit_coveredBits (i : ℕ) :
    coveredBits.testBit i = true ↔ ∃ m ∈ representativeMasks, ∃ r : Fin 24, moved r m = i := by
  rw [coveredBits, testBit_foldl]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, bit_orbitBits]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem coveredBits_check : coveredBits = 2^8192 - 1 := by
  decide +kernel

private theorem exists_inverse_index (r : Fin 24) :
    ∃ s : Fin 24, ∀ i, axisTable s (axisTable r i) = i := by
  fin_cases r <;> decide +kernel

-- Five bits per composition index, starting at the low end of each row.
private def compositionRows : Fin 24 → ℕ :=
  ![0xbdab49ca307b9ac5a928398a418820, 0x8c1ee6b2f6ad2724a16a31c6229001, 0xad2f694d6a4a0e68c1ee6b08508062,
    0x5a92839ab4bda537ba306342021443, 0x7ba30635285a8c7bdab49c843004a4, 0x4a16a31dee8c18dad2f694c0110c85,
    0xb5e72ad2116b1ee290620816a4a0e6, 0x845ac7bad79cab4188a4005285a8c7, 0x9cad7a54a418820845ac7b94b39928,
    0x2906208272b5e956b21173ce652d09, 0x6b21173c6229001b5e72ad10931d6a, 0x188a4005ac845cf9cad7a54c74254b,
    0xa5653bd94b399282142018a307b9ac, 0x52ce64a29594ef60808510dee8c18d, 0x94e95b5c850806252ce64a2116b1ee,
    0x2142018a53a56d73994b425ac845cf, 0x3994b4242021443a5653bd9cf63630, 0x808510ce652d0994e95b5d8d73e11,
    0x73d8d8c10931d6a10c01292f6ad272, 0x424c75a9cf6363000443216b4bda53, 0x635cf84443004a4424c75aad79cab4,
    0x10c012918d73e1131d0952e72b5e95, 0x31d0952c0110c8573d8d8c29594ef6, 0x443214c74254b635cf84653a56d7]

private def compositionIndex (r s : Fin 24) : Fin 24 :=
  Fin.ofNat 24 ((compositionRows r >>> (5 * s.val)) &&& 31)

private theorem composition_check : ∀ r s i,
    axisTable (compositionIndex r s) i = axisTable r (axisTable s i) := by
  intro r
  fin_cases r <;> decide +kernel

private theorem undo_map (S : Finset (Fin 13)) {r s : Fin 24}
    (h : ∀ i, axisTable s (axisTable r i) = i) :
    (S.map (axis r).toEmbedding).map (axis s).toEmbedding = S := by
  rw [Finset.map_map]
  have he : (axis r).toEmbedding.trans (axis s).toEmbedding = Function.Embedding.refl _ := by
    apply Function.Embedding.ext
    intro i
    exact h i
  rw [he, Finset.map_refl]

private theorem compose_map (S : Finset (Fin 13)) {r s t : Fin 24}
    (h : ∀ i, axisTable t i = axisTable r (axisTable s i)) :
    (S.map (axis s).toEmbedding).map (axis r).toEmbedding = S.map (axis t).toEmbedding := by
  rw [Finset.map_map]
  congr 1
  apply Function.Embedding.ext
  intro i
  exact (h i).symm

/-- Every support meets the fixed representative list. -/
theorem representative_cover (S : Finset (Fin 13)) :
    ∃ r : Fin 24, S.map (axis r).toEmbedding ∈ representatives := by
  have hb : coveredBits.testBit (mask S) = true := by
    rw [coveredBits_check, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (mask_lt S)
  obtain ⟨m, hm, r, hr⟩ := (bit_coveredBits _).mp hb
  have he : (decode m).map (axis r).toEmbedding = S :=
    mask_injective ((moved_eq r m).symm.trans hr)
  obtain ⟨s, hs⟩ := exists_inverse_index r
  refine ⟨s, ?_⟩
  rw [← he, undo_map _ hs]
  exact Finset.mem_map_of_mem decodeEmbedding (List.mem_toFinset.mpr hm)

/-- An orbit representative preserves the support cardinality bound. -/
theorem representative_cover_upTo (k : ℕ) (S : Finset (Fin 13)) (hS : S.card ≤ k) :
    ∃ r : Fin 24, S.map (axis r).toEmbedding ∈ representativesUpTo k := by
  obtain ⟨r, hr⟩ := representative_cover S
  exact ⟨r, Finset.mem_filter.mpr ⟨hr, by simpa only [Finset.card_map] using hS⟩⟩

private def isMaximum (m : Mask) : Bool :=
  (List.finRange 24).all fun r => decide (moved r m ≤ m.val)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem maxima_check : representativeMasks.all isMaximum = true := by
  decide +kernel

private theorem representative_maximum {S : Finset (Fin 13)} (hS : S ∈ representatives)
    (r : Fin 24) : mask (S.map (axis r).toEmbedding) ≤ mask S := by
  obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hS
  have hm' := List.all_eq_true.mp maxima_check m (List.mem_toFinset.mp hm)
  have hr := List.all_eq_true.mp hm' r (List.mem_finRange r)
  change mask ((decode m).map (axis r).toEmbedding) ≤ mask (decode m)
  rw [mask_decode, ← moved_eq]
  exact of_decide_eq_true hr

/-- Any representative reached from a support has its lexicographically least
axis tuple. The maximum mask expresses that same minimum. -/
theorem representative_is_canonical (S : Finset (Fin 13)) {r : Fin 24}
    (hr : S.map (axis r).toEmbedding ∈ representatives) (s : Fin 24) :
    mask (S.map (axis s).toEmbedding) ≤ mask (S.map (axis r).toEmbedding) := by
  obtain ⟨r', hr'⟩ := exists_inverse_index r
  have h := representative_maximum hr (compositionIndex s r')
  rw [← compose_map _ (composition_check s r'), undo_map _ hr'] at h
  exact h

/-- The list has one representative per orbit. -/
theorem representative_unique (S : Finset (Fin 13)) {r s : Fin 24}
    (hr : S.map (axis r).toEmbedding ∈ representatives)
    (hs : S.map (axis s).toEmbedding ∈ representatives) :
    S.map (axis r).toEmbedding = S.map (axis s).toEmbedding :=
  mask_injective (le_antisymm (representative_is_canonical S hs r)
    (representative_is_canonical S hr s))

private theorem decode_card (m : Mask) : (decode m).card = m.val.bitIndices.length := by
  simpa only [Finset.card_map, List.toFinset_card_of_nodup m.val.bitIndices_nodup]
    using congrArg Finset.card (decode_bits m)

set_option maxRecDepth 12000 in
private theorem row_sizes_check :
    representativeRows.zipIdx.all
      (fun (ms, k) => ms.all (fun m => decide (m.val.bitIndices.length = k))) = true := by
  decide +kernel

private theorem bits_of_row {k : ℕ} (hk : k < representativeRows.length)
    {m : Mask} (hm : m ∈ representativeRows[k]) : m.val.bitIndices.length = k := by
  have hp : (representativeRows[k], k) ∈ representativeRows.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hk)
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp row_sizes_check _ hp) m hm)

private theorem filter_masks_eq_row (k : ℕ) (hk : k < representativeRows.length) :
    (representativeMasks.toFinset.filter fun m => m.val.bitIndices.length = k) =
      representativeRows[k].toFinset := by
  ext m
  simp only [Finset.mem_filter, List.mem_toFinset, representativeMasks, List.mem_flatten]
  constructor
  · rintro ⟨⟨ms, hms, hm⟩, hb⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hms
    obtain rfl : j = k := (bits_of_row hj hm).symm.trans hb
    exact hm
  · intro hm
    exact ⟨⟨_, List.getElem_mem hk, hm⟩, bits_of_row hk hm⟩

private theorem count_of_mask_list (k count : ℕ) (hk : k < representativeRows.length)
    (h : representativeRows[k].IsChain (· > ·) ∧ representativeRows[k].length = count) :
    (representativesOfSize k).card = count := by
  have hn : representativeRows[k].Nodup := h.1.pairwise.imp (fun hlt => ne_of_gt hlt)
  simp only [representativesOfSize, representatives, Finset.filter_map, Finset.card_map]
  change (representativeMasks.toFinset.filter fun m => (decode m).card = k).card = count
  simp only [decode_card, filter_masks_eq_row k hk]
  exact (List.toFinset_card_of_nodup hn).trans h.2

/-- The four-, five-, and six-axis orbit counts. -/
theorem representative_counts :
    (representativesOfSize 4).card = 51 ∧
    (representativesOfSize 5).card = 81 ∧
    (representativesOfSize 6).card = 106 := by
  exact ⟨count_of_mask_list 4 51 (by decide) (by decide +kernel),
    count_of_mask_list 5 81 (by decide) (by decide +kernel),
    count_of_mask_list 6 106 (by decide) (by decide +kernel)⟩

end OMA.MDO4.ContactOrbitCover
