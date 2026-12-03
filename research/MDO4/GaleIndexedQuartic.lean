import MDO4.GaleScoreRectangle
import MDO4.GaleVolumeQuartic

/-! The indexed complementary-minor quartic and its ordered-rectangle presentation. -/
namespace OMA.MDO4.GaleIndexedQuartic

open scoped BigOperators
open GaleMatchingCoordinates (Edge Matching matching extend linear)
open GaleScoreRectangle (scoreProduct scoreRectangle)
open PairedMatchingDiscriminant (Four diamond pairedDiscriminant)

-- The rows follow FOUR_SETS and quartic_terms in the exact Python verifier.
private def cutCodes : Fin 35 → ℕ := ![
  0xfac688, 0xfab888, 0xfa3a88, 0xf63c88, 0xd63e88, 0xfaa8c8, 0xfa2ac8, 0xf62cc8,
  0xd62ec8, 0xf9ab08, 0xf5ad08, 0xd5af08, 0xf1ad48, 0xd1af48, 0xb1af88, 0xfa98d0,
  0xfa1ad0, 0xf61cd0, 0xd61ed0, 0xf99b10, 0xf59d10, 0xd59f10, 0xf19d50, 0xd19f50,
  0xb19f90, 0xf91b18, 0xf51d18, 0xd51f18, 0xf11d58, 0xd11f58, 0xb11f98, 0xed1d60,
  0xcd1f60, 0xad1fa0, 0x8d1fa8
]

private def cellCodes : Fin 35 → ℕ := ![
  0x201e0200, 0x26240806, 0x2c2a0e0c, 0x32301412, 0x38361a18, 0x4442120c, 0x4a481406,
  0x504e0e08, 0x5654100a, 0x68661600, 0x6e6c1002, 0x74720e04, 0x8c8a0a04, 0x92900802,
  0xb0ae0600, 0x4e48302a, 0x50423224, 0x4a442c26, 0x4c462e28, 0x6e60341e, 0x68622e20,
  0x6a642c22, 0x86802822, 0x88822620, 0xa6a0241e, 0x705a523c, 0x6a5c4c3e, 0x685e4a40,
  0x887a4640, 0x867c443e, 0xa49a423c, 0x827c645e, 0x807a625c, 0x9e98605a, 0x9c967e78
]

private def termCodes : Fin 48 → ℕ := ![
  0x888906c00, 0xd16d9508a, 0xe1ae9910c, 0x808904b81, 0xc96d9300b, 0xe1cf1910f,
  0x786882a01, 0xc98e12f8d, 0xd9cf17091, 0x784802980, 0xd18e14f8e, 0xd9ae97010,
  0x89090ef01, 0xa16a95083, 0xb1ab99105, 0x81090ce80, 0x996a93002, 0xb1cc19106,
  0x78e88ad00, 0x998b12f84, 0xa9cc17088, 0x78c80ac81, 0xa18b14f87, 0xa9ab97009,
  0x1008f86c81, 0xb96b1480b, 0xa9aa1878d, 0x1088f84d00, 0xc16b1288a, 0xa9c99878e,
  0x1107002e80, 0xc18a9290c, 0xb1c996810, 0x1105082f01, 0xb98a9490f, 0xb1aa16891,
  0x1010f8e980, 0xe96e14802, 0xd9ad18784, 0x1090f8ca01, 0xf16e12883, 0xd9cc98787,
  0x110f00ab81, 0xf18d92905, 0xe1cc96809, 0x110d08ac00, 0xe98d94906, 0xe1ad16888
]

private def transferCodes : Fin 48 → ℕ := ![
  0x11d48a4d12098b189a074558273a4432386e742712f8947d88200910f80, 0x105417db9b81083637143f565d746a081ce4e85adaf16d8610c8632308b,
  0xfd39f631d820545461841547b9272041121246ad2e9e5fe20d83413f8d, 0x11930a0b928688159705435625384030346c70230af09c8578281919081,
  0x1012979a1b000b3334123d585b76660a28e6ec5ee2f9758e00c0932b18a, 0xf5226ea9e8285d45519405599b070000d5d6072d6ee5e7628e84504e8f,
  0x1553cdcc4f0b099a188658453a27461612524e0dd98ce08548281919081, 0x10146d741b0006e6e81c3d43b8c27a0a1f81845d6d86daf218588dd5e11,
  0xf54de2399828c45c71940467a8870003b0b10497991f209f030dbfc10c, 0x15124d8acf88069715845643382542140e504a09d184e87d38200910f80,
  0x1052ed329b8109e3e51a3f45b6c476082b838859758ee2fa0850bdddf10, 0xfd365ab1a820cd4d618414798a6720437474c517d966a81f840eced00e,
  0xa4d11d492848e27a90f273a455846162caab0470ae10cf5e8280201e81, 0x8cc995c15818d36b81521386376520a28e6ec5ef2d9856e185832f2d83,
  0x84c20e397828c45c719233681945a062523286eead1fde6288863e3c85, 0xa0b919312038d24a60d25384356421420a8ac4312d914fdd8201209f80,
  0x88b191a95008e33b5131f3a61744e081ce4e85afae18d76085042fae82, 0x7caa86b18820cd4d61822379fb25802195f6476eed6765e20b894d4b87,
  0xdcc5553cf8e04a9278e3a2758454432268e8a2dd17558fda8201209f80, 0x88ceef3950083e6671d1f25bec462082b838859856ef2da10c8dda5b09,
  0x7cd5fa31382054546182228808658022f090c4d917a09f1f8608bcbe04, 0xd8ad5124f0d03a6248c3825564340301a8c8629d96d60f598280201e81,
  0x8cb6eb2158184e3641b2127bcc25e0a1f81845d8d76fae200c0edadc08, 0x84be72a948285d4551923299ea45a0623454855957e8269f090bcbcd06,
  0x196817e69f090bcbcd0663be5db880303b6b7021d9616cf598280201e81, 0x8e78a69168188d1521521bc27c25e0a1f81845ce158950d00c06a3218a,
  0x8670bea948285d4551923ba2dc85606138d906cd950ad24f0d03a6248c, 0x1920979f1f8608bcbe0461bc5bb6843237696c25d15974fda8201209f80,
  0x8a00a2196008bc243131fbe25c462082b838858e9609d1510c89a3a28b, 0x7df8d6313820545461822bb33ce54020f999c74dd54c53cf8e04a9278e,
  0x2ee76d65e20b894d4b87be63b85d821410beba0b1116d8fdd8201209f80, 0x8a7cdec96008657d91d1f613a744e081ce4e858950ce159085082a2b10,
  0x7e84aab18820cd4d61822642c6a540238ced44ca118b9312038d24a60d, 0x2e9fed1e6288863e3c85bc61b65b86160cbcb60f090ee0f5e8280201e81,
  0x8e04da516818948ca1b21633876520a28e6ec5c9d14e9611858b2aac11, 0x860cc2397828c45c71923653270560634dae054a51cd1492848e27a90f,
  0x17e699681f840eced00e5db863be82142f777c41d0e9847d38200910f80, 0x106611e99c810dd1d3143fb645c476082b83885958e10c9508503941282,
  0xfe5936b1a820cd4d61841b44bca6e04278f946950d924acf8806971584, 0x179f19209f030dbfc10c5bb661bc861623757845d8e18c8548281919081,
  0x101e91a21c000ec2c4123db843c27a0a1f81845d60e9149d18584949383, 0xf5e14e399828c45c71940b551d06c001b9ba07154dd3cc4f0b099a1886,
  0x2d65eee7628e84504e8fb85dbe63803024cac62b089ef08578281919081, 0x1026556c1c000357581c3d5b5876660a28e6ec5d0c9558e100c0d1b1c08,
  0xf66d22a9e8285d45519405e4a686c002cccd04918a130b928688159705, 0x2d1e6e9fe20d83413f8db65bbc61843218c8c22f1096f87d88200910f80,
  0x105ed5249c810448491a3f5d56746a081ce4e859149d60e910c8e1b9d09, 0xfdf53a31d8205454618415f506e6e0420d8dc511ca548d12098b189a07
]

private def termNumber : Fin 48 → Fin 48 := ![
  0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10, 12, 13, 14, 15,
  16, 17, 18, 20, 19, 21, 23, 22, 24, 25, 26, 27, 28, 29, 30, 32,
  31, 33, 35, 34, 36, 37, 38, 39, 40, 41, 42, 44, 43, 45, 47, 46
]

private def digit (n width i : ℕ) : ℕ := (n >>> (width*i)) % 2^width

private def toFin (n : ℕ) (h : 0 < n) (a : ℕ) : Fin n := ⟨a % n, Nat.mod_lt _ h⟩

/-- The retained increasing quadruple contains vertex zero. -/
def firstFour (j : Fin 35) (i : Fin 4) : Fin 8 := toFin 8 (by decide) (digit (cutCodes j) 3 i.val)

/-- The complementary increasing quadruple. -/
def secondFour (j : Fin 35) (i : Fin 4) : Fin 8 := toFin 8 (by decide) (digit (cutCodes j) 3 (i.val+4))

private abbrev Code := Bool × Fin 105

private def decodeCell (n : ℕ) : Code := (n.testBit 0, toFin 105 (by decide) (n/2))

private def canonicalCodes (j : Fin 35) (i : Fin 4) : Code := decodeCell (digit (cellCodes j) 8 i.val)

/-- The 00, 01, 10, and 11 cells of a canonical split. -/
def cells (j : Fin 35) (i : Fin 4) : Fin 105 := (canonicalCodes j i).2

private def sign (negative : Bool) : ℤ := if negative then -1 else 1

def termSign (r : Fin 48) : ℤ := sign ((termCodes r).testBit 0)

def termIndices (r : Fin 48) (i : Fin 6) : Fin 35 :=
  toFin 35 (by decide) (digit (termCodes r / 2) 6 i.val)

def rectangleValues {K : Type*} [CommRing K] (x : Fin 14 → K) (j : Fin 35) : K :=
  let y := fun i => extend x (cells j i)
  y 1 * y 2 - y 0 * y 3

private def discriminant {K : Type*} [CommRing K] (a b c : K) : K :=
  (a-b-c)^2 - 4*b*c

private def triple {K : Type*} [CommRing K] (f : Fin 6 → K) : K :=
  discriminant (f 0*f 1) (f 2*f 3) (f 4*f 5)

private def indexedTerm {K : Type*} [CommRing K] (v : Fin 35 → K) (r : Fin 48) : K :=
  (termSign r : K) * triple (v ∘ termIndices r)

/-- Exactly the 48 signed discriminants on the 35 indexed rectangles. -/
def indexedQuartic {K : Type*} [CommRing K] (x : Fin 14 → K) : K :=
  ∑ r, indexedTerm (rectangleValues x) r

private def orient (e : Edge) : Edge := if e.1 ≤ e.2 then e else e.swap
private def edgeSign (e : Edge) : ℤ := if e.1 ≤ e.2 then 1 else -1
private def direction (m : Matching) : ℤ := (m.map edgeSign).prod

private def lookup (m : Matching) : Option (Fin 105) :=
  (List.finRange 105).find? fun j => (m.map orient).isPerm (matching j)

private def encodeCell (m : Matching) : Option Code :=
  (lookup m).map fun j => (direction m == -1, j)

private def cellValue {K : Type*} [CommRing K] (x : Fin 14 → K) (c : Code) : K :=
  (sign c.1 : K) * extend x c.2

private theorem direction_sign (m : Matching) : direction m = 1 ∨ direction m = -1 := by
  induction m with
  | nil => simp [direction]
  | cons e m ih =>
    change edgeSign e * direction m = 1 ∨ edgeSign e * direction m = -1
    by_cases he : e.1 ≤ e.2 <;> rcases ih with h | h <;> simp [edgeSign, he, h]

private theorem scoreProduct_eq_cell {K : Type*} [CommRing K] (x : Fin 14 → K)
    (m : Matching) (c : Code) (h : encodeCell m = some c) :
    scoreProduct x m = cellValue x c := by
  change (direction m : K) * ((lookup m).map (extend x)).getD 0 = _
  cases hm : lookup m with
  | none => simp [encodeCell, hm] at h
  | some j =>
    have hc : (direction m == -1, j) = c := by simpa [encodeCell, hm] using h
    subst c
    rcases direction_sign m with s | s <;> simp [cellValue, sign, s]

private def pairs (I : Four (Fin 8)) (second : Bool) : Matching :=
  if second then [(I 0,I 2),(I 1,I 3)] else [(I 0,I 1),(I 2,I 3)]

private def edges (I J : Four (Fin 8)) (s t : Bool) : Matching := pairs I s ++ pairs J t

private def encodeRectangle (I J : Four (Fin 8)) (i : Fin 4) : Option Code :=
  encodeCell (edges I J (i.val.testBit 1) (i.val.testBit 0))

private def evalRectangle {K : Type*} [CommRing K] (x : Fin 14 → K) (c : Fin 4 → Code) : K :=
  cellValue x (c 1) * cellValue x (c 2) - cellValue x (c 0) * cellValue x (c 3)

private theorem scoreRectangle_eq_code {K : Type*} [CommRing K] (x : Fin 14 → K)
    (I J : Four (Fin 8)) (c : Fin 4 → Code) (hc : ∀ i, encodeRectangle I J i = some (c i)) :
    scoreRectangle x I J = evalRectangle x c := by
  change scoreProduct x (edges I J false true) * scoreProduct x (edges I J true false) -
    scoreProduct x (edges I J false false) * scoreProduct x (edges I J true true) = _
  have h (i : Fin 4) :
      scoreProduct x (edges I J (i.val.testBit 1) (i.val.testBit 0)) = cellValue x (c i) :=
    scoreProduct_eq_cell x _ _ (hc i)
  exact congrArg₂ (· - ·) (congrArg₂ (· * ·) (h 1) (h 2)) (congrArg₂ (· * ·) (h 0) (h 3))

private theorem canonical_positive (j : Fin 35) (i : Fin 4) : (canonicalCodes j i).1 = false := by
  revert j i
  decide +kernel

private theorem canonical_eq_eval {K : Type*} [CommRing K] (x : Fin 14 → K) (j : Fin 35) :
    rectangleValues x j = evalRectangle x (canonicalCodes j) := by
  simp [rectangleValues, evalRectangle, cellValue, sign, cells, canonical_positive]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
private theorem canonical_lookup (j : Fin 35) (i : Fin 4) :
    encodeRectangle (firstFour j) (secondFour j) i = some (canonicalCodes j i) := by
  revert i
  fin_cases j <;> decide +kernel

/-- The indexed row is the original rectangle of the two increasing quadruples. -/
theorem rectangleValues_eq_scoreRectangle {K : Type*} [CommRing K] (x : Fin 14 → K) (j : Fin 35) :
    rectangleValues x j = scoreRectangle x (firstFour j) (secondFour j) :=
  (canonical_eq_eval x j).trans (scoreRectangle_eq_code x _ _ _ (canonical_lookup j)).symm

private def coefficient (c : Code) (i : Fin 14) : ℤ := sign c.1 * linear c.2 i

private def bilinear (c : Fin 4 → Code) (i j : Fin 14) : ℤ :=
  coefficient (c 1) i * coefficient (c 2) j - coefficient (c 0) i * coefficient (c 3) j

private def symmetric (c : Fin 4 → Code) (i j : Fin 14) : ℤ := bilinear c i j + bilinear c j i

private theorem cellValue_eq_sum {K : Type*} [CommRing K] (x : Fin 14 → K) (c : Code) :
    cellValue x c = ∑ i, (coefficient c i : K) * x i := by
  simp [cellValue, coefficient, extend, Finset.mul_sum, mul_assoc]

private theorem product_linear {K : Type*} [CommRing K] (x : Fin 14 → K) (a b : Fin 14 → ℤ) :
    (∑ i, (a i : K) * x i) * (∑ j, (b j : K) * x j) =
      ∑ i, ∑ j, (↑(a i * b j) : K) * x i * x j := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem evalRectangle_eq_sum {K : Type*} [CommRing K] (x : Fin 14 → K) (c : Fin 4 → Code) :
    evalRectangle x c = ∑ i, ∑ j, (bilinear c i j : K) * x i * x j := by
  simp only [evalRectangle, cellValue_eq_sum, product_linear, ← Finset.sum_sub_distrib,
    bilinear, Int.cast_sub, sub_mul]

private theorem twice_evalRectangle {K : Type*} [CommRing K] (x : Fin 14 → K) (c : Fin 4 → Code) :
    2 * evalRectangle x c = ∑ i, ∑ j, (symmetric c i j : K) * x i * x j := by
  have reverse : evalRectangle x c = ∑ i, ∑ j, (bilinear c j i : K) * x i * x j := by
    rw [evalRectangle_eq_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ = evalRectangle x c + evalRectangle x c := two_mul _
    _ = _ := by
      nth_rw 1 [evalRectangle_eq_sum]
      rw [reverse]
      simp only [symmetric, Int.cast_add, add_mul, Finset.sum_add_distrib]

private def ordered (i : Fin 3) (v : Four (Fin 8)) : Four (Fin 8) :=
  (![v, ![v 0,v 2,v 1,v 3], ![v 0,v 3,v 1,v 2]] : Fin 3 → Four (Fin 8)) i

private def chosen (r : Fin 48) (i : Fin 4) : Bool := (r.val / 3).testBit (3-i.val)
private def pairing (r : Fin 48) : Fin 3 := toFin 3 (by decide) r.val
private def rawSign (r : Fin 48) : ℤ := sign (chosen r 0) * sign (chosen r 1) * sign (chosen r 2) * sign (chosen r 3)

private def selected (r : Fin 48) : Four (Fin 8) :=
  ordered (pairing r) (fun i => GaleVolumeQuartic.matching (i, chosen r i))

private def other (r : Fin 48) : Four (Fin 8) :=
  fun i => GaleVolumeQuartic.matching (i, !chosen r i)

private def query (r : Fin 48) (k : Fin 6) : Four (Fin 8) × Four (Fin 8) :=
  let u := selected r
  let v := ordered (toFin 3 (by decide) (k.val/2)) (other r)
  if k.val.testBit 0 then (diamond (u 0) (u 1) (v 2) (v 3), diamond (u 2) (u 3) (v 0) (v 1))
  else (diamond (u 0) (u 1) (v 0) (v 1), diamond (u 2) (u 3) (v 2) (v 3))

private def canonicalIndex (r : Fin 48) (i : Fin 6) : Fin 35 :=
  toFin 35 (by decide) (digit (transferCodes r) 39 i.val / 2 % 64)

private def orientation (r : Fin 48) (i : Fin 6) : ℤ :=
  sign ((digit (transferCodes r) 39 i.val).testBit 0)

private def rawCodes (r : Fin 48) (i : Fin 6) (j : Fin 4) : Code :=
  decodeCell (digit (digit (transferCodes r) 39 i.val / 128) 8 j.val)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 200000000 in
private theorem raw_lookup (r : Fin 48) (i : Fin 6) (j : Fin 4) :
    encodeRectangle (query r i).1 (query r i).2 j = some (rawCodes r i j) := by
  revert i j
  fin_cases r <;> decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 200000000 in
private theorem raw_coefficients (r : Fin 48) (i : Fin 6) (p q : Fin 14) :
    symmetric (rawCodes r i) p q = orientation r i * symmetric (canonicalCodes (canonicalIndex r i)) p q := by
  revert i p q
  fin_cases r <;> decide +kernel

private theorem raw_rectangle (x : Fin 14 → ℝ) (r : Fin 48) (i : Fin 6) :
    scoreRectangle x (query r i).1 (query r i).2 =
      (orientation r i : ℝ) * rectangleValues x (canonicalIndex r i) := by
  rw [scoreRectangle_eq_code x _ _ _ (raw_lookup r i), canonical_eq_eval]
  have htarget : 2 * evalRectangle x (rawCodes r i) =
      (orientation r i : ℝ) * (2 * evalRectangle x (canonicalCodes (canonicalIndex r i))) := by
    rw [twice_evalRectangle, twice_evalRectangle]
    simp only [raw_coefficients, Int.cast_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  linarith only [htarget]

private def rawTerm (f : Four (Fin 8) → Four (Fin 8) → ℝ) (r : Fin 48) : ℝ :=
  triple (fun i => f (query r i).1 (query r i).2)

private theorem rawTerm_eq_paired (f : Four (Fin 8) → Four (Fin 8) → ℝ) (r : Fin 48) :
    rawTerm f r = pairedDiscriminant f (selected r 0) (selected r 1) (selected r 2) (selected r 3)
      (other r 0) (other r 1) (other r 2) (other r 3) := by
  simp [rawTerm, triple, query, ordered, toFin, pairedDiscriminant, discriminant,
    PairedMatchingDiscriminant.discriminant, Matrix.cons_val]
  ring

private def diff (f : Bool → ℝ) : ℝ := f false - f true

private theorem diff_eq_sum (f : Bool → ℝ) : diff f = ∑ b : Bool, (sign b : ℝ) * f b := by
  simp [diff, sign, sub_eq_add_neg, add_comm]

private abbrev Label := Bool × Bool × Bool × Bool × Fin 3

private def bit (b : Bool) : ℕ := if b then 1 else 0

private def labelIndex (v : Label) : Fin 48 :=
  toFin 48 (by decide) (24 * bit v.1 + 12 * bit v.2.1 + 6 * bit v.2.2.1 +
    3 * bit v.2.2.2.1 + v.2.2.2.2.val)

private theorem labelIndex_bijective : Function.Bijective labelIndex := by decide +kernel

private theorem labelIndex_data (v : Label) :
    chosen (labelIndex v) 0 = v.1 ∧ chosen (labelIndex v) 1 = v.2.1 ∧
    chosen (labelIndex v) 2 = v.2.2.1 ∧ chosen (labelIndex v) 3 = v.2.2.2.1 ∧
    pairing (labelIndex v) = v.2.2.2.2 := by
  revert v
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 15000000 in
private theorem alternate_indexed (f : Bool → Bool → Bool → Bool → Fin 3 → ℝ) :
    GaleVolumeQuartic.alternate (fun a b c d => f a b c d 0 + f a b c d 1 + f a b c d 2) =
      ∑ r : Fin 48, (rawSign r : ℝ) * f (chosen r 0) (chosen r 1) (chosen r 2) (chosen r 3) (pairing r) := by
  change (diff fun a => diff fun b => diff fun c => diff fun d =>
    f a b c d 0 + f a b c d 1 + f a b c d 2) = _
  let term (r : Fin 48) := (rawSign r : ℝ) *
    f (chosen r 0) (chosen r 1) (chosen r 2) (chosen r 3) (pairing r)
  have ht (v : Label) : term (labelIndex v) =
      ((sign v.1 * sign v.2.1 * sign v.2.2.1 * sign v.2.2.2.1 : ℤ) : ℝ) *
        f v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 := by
    obtain ⟨h0,h1,h2,h3,h4⟩ := labelIndex_data v
    simp only [term, rawSign, h0, h1, h2, h3, h4]
  let term' (v : Label) :=
    ((sign v.1 * sign v.2.1 * sign v.2.2.1 * sign v.2.2.2.1 : ℤ) : ℝ) *
      f v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2
  change _ = ∑ r, term r
  calc
    _ = ∑ v, term' v := by
      simp only [term', Fintype.sum_prod_type]
      simp_rw [diff_eq_sum, ← Fin.sum_univ_three, Finset.mul_sum]
      simp only [Int.cast_mul, mul_assoc]
    _ = ∑ v : Label, term (labelIndex v) := Finset.sum_congr rfl fun v _ => (ht v).symm
    _ = _ := (Equiv.ofBijective labelIndex labelIndex_bijective).sum_comp term

private theorem quartic_as_raw (f : Four (Fin 8) → Four (Fin 8) → ℝ) :
    GaleVolumeQuartic.quartic f = ∑ r, (rawSign r : ℝ) * rawTerm f r := by
  let g (a b c d : Bool) (p : Fin 3) :=
    let u := ordered p (fun i => GaleVolumeQuartic.matching (i, (![a,b,c,d] : Fin 4 → Bool) i))
    let v := fun i => GaleVolumeQuartic.matching (i, ! (![a,b,c,d] : Fin 4 → Bool) i)
    pairedDiscriminant f (u 0) (u 1) (u 2) (u 3) (v 0) (v 1) (v 2) (v 3)
  change GaleVolumeQuartic.alternate (fun a b c d => g a b c d 0 + g a b c d 1 + g a b c d 2) = _
  rw [alternate_indexed]
  apply Finset.sum_congr rfl
  intro r _
  rw [rawTerm_eq_paired]
  have hchoice : (![chosen r 0, chosen r 1, chosen r 2, chosen r 3] : Fin 4 → Bool) = chosen r := by
    funext i
    fin_cases i <;> rfl
  simp only [g, hchoice, selected, other]

private def canonicalPair (a b : Fin 35) : Fin 35 × Fin 35 := (min a b,max a b)

private def products (f : Fin 6 → Fin 35) : List (Fin 35 × Fin 35) :=
  [canonicalPair (f 0) (f 1), canonicalPair (f 2) (f 3), canonicalPair (f 4) (f 5)]

private def discList (v : List ℝ) : ℝ := 2 * (v.map fun a => a^2).sum - v.sum^2

private theorem discList_perm {v w : List ℝ} (h : v.Perm w) : discList v = discList w := by
  rw [discList, discList, h.sum_eq, (h.map fun a => a^2).sum_eq]

private theorem evalPair_minmax (v : Fin 35 → ℝ) (a b : Fin 35) :
    v (min a b) * v (max a b) = v a * v b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, mul_comm]

private theorem triple_eq_products (v : Fin 35 → ℝ) (i : Fin 6 → Fin 35) :
    triple (v ∘ i) = discList ((products i).map fun ab => v ab.1 * v ab.2) := by
  simp only [triple, discriminant, Function.comp_apply, discList, products, canonicalPair, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, evalPair_minmax]
  ring

private theorem product_indices (r : Fin 48) :
    (products (canonicalIndex r)).Perm (products (termIndices (termNumber r))) := by
  revert r
  decide +kernel

private theorem raw_directions (r : Fin 48) :
    let e := orientation r 0*orientation r 1
    orientation r 2*orientation r 3 = e ∧ orientation r 4*orientation r 5 = e ∧ e^2 = 1 := by
  revert r
  decide +kernel

private theorem raw_sign_eq (r : Fin 48) : rawSign r = termSign (termNumber r) := by
  revert r
  decide +kernel

private theorem termNumber_bijective : Function.Bijective termNumber := by decide +kernel

private theorem triple_eq_of_products_perm (v : Fin 35 → ℝ) (k l : Fin 6 → Fin 35)
    (h : (products k).Perm (products l)) : triple (v ∘ k) = triple (v ∘ l) := by
  rw [triple_eq_products v k, triple_eq_products v l]
  exact discList_perm (h.map (fun ab => v ab.1 * v ab.2))

private theorem discriminant_scaled (e a b c : ℝ) :
    discriminant (e*a) (e*b) (e*c) = e^2 * discriminant a b c := by
  unfold discriminant
  ring

set_option maxHeartbeats 2000000 in
private theorem rawTerm_eq_indexed (x : Fin 14 → ℝ) (r : Fin 48) :
    rawTerm (scoreRectangle x) r = triple (rectangleValues x ∘ termIndices (termNumber r)) := by
  have product_perm := triple_eq_of_products_perm (rectangleValues x) _ _ (product_indices r)
  rw [← product_perm]
  obtain ⟨h₁,h₂,hs⟩ := raw_directions r
  let e : ℤ := orientation r 0 * orientation r 1
  have he : (e : ℝ)^2 = 1 := by exact_mod_cast hs
  have h (a b : Fin 6) (hab : orientation r a * orientation r b = e) :
      scoreRectangle x (query r a).1 (query r a).2 * scoreRectangle x (query r b).1 (query r b).2 =
        (e : ℝ) * (rectangleValues x (canonicalIndex r a) * rectangleValues x (canonicalIndex r b)) := by
    simp only [raw_rectangle]
    rw [← hab, Int.cast_mul]
    ring
  simp only [rawTerm, triple, h 0 1 rfl, h 2 3 h₁, h 4 5 h₂, Function.comp_apply,
    discriminant_scaled, he, one_mul]

/-- The Python-indexed quartic equals the ordered geometric formula for every real score. -/
theorem indexedQuartic_eq_quartic (x : Fin 14 → ℝ) :
    indexedQuartic x = GaleVolumeQuartic.quartic (scoreRectangle x) := by
  rw [quartic_as_raw]
  simp only [raw_sign_eq, rawTerm_eq_indexed, indexedQuartic]
  exact ((Equiv.ofBijective termNumber termNumber_bijective).sum_comp (indexedTerm (rectangleValues x))).symm

end OMA.MDO4.GaleIndexedQuartic
