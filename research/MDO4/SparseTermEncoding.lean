import MDO4.SectionPolynomial

/-! Decode integer differences and coefficients into sparse multivariate polynomial terms. -/
namespace OMA.MDO4.SparseTermEncoding

open SectionPolynomial (Term)

private abbrev Pair := ℤ × ℤ

private def readVar : ℕ → ℕ → ℕ × ℕ
  | 0, v => (0,v)
  | fuel+1, v =>
    let b := v%256
    let rest := v/256
    if b<128 then (b,rest) else
      let next := readVar fuel rest
      (b-128+128*next.1,next.2)

private def signed (v : ℕ) : ℤ :=
  if v%2=0 then (v/2 : ℕ) else -((v/2 : ℕ) : ℤ)-1

private def repeatPair (distance : ℕ) : ℕ → Array Pair → Array Pair
  | 0, a => a
  | k+1, a => repeatPair distance k (a.push (a[a.size-distance]?.getD (0,0)))

private def readPairs (dictionary : Array Pair) (wanted : ℕ) : ℕ → ℕ → Array Pair → Array Pair
  | 0, _, a => a
  | fuel+1, v, a =>
    if wanted≤a.size then a else
      let b := v%256
      let rest := v/256
      if b<127 then readPairs dictionary wanted fuel rest (a.push (dictionary[b]?.getD (0,0)))
      else if b=127 then
        let gap := readVar 64 rest
        let coefficient := readVar 64 gap.2
        readPairs dictionary wanted fuel coefficient.2 (a.push (signed gap.1,signed coefficient.1))
      else
        let distance := readVar 64 rest
        readPairs dictionary wanted fuel distance.2 (repeatPair distance.1 (b-128+3) a)

private def fromPairs {s : ℕ} (bases : Fin s → ℕ) : List Pair → ℤ → List (Term s) → List (Term s)
  | [], _, a => a.reverse
  | p::l, index, a =>
    let next := index+p.1
    let exponent := fun i : Fin s => next.toNat/((List.ofFn bases).drop (i.val+1)).prod % bases i
    fromPairs bases l next (⟨p.2,exponent⟩::a)

/-- Interpret an integer as a sparse coefficient table. The dictionary contains common
pairs of mixed-radix address differences and signed coefficients. A backreference repeats
previous pairs in the same table. -/
def decode {s : ℕ} (dictionary : Array (ℤ × ℤ)) (bases : Fin s → ℕ) (length packed : ℕ) :
    List (Term s) :=
  fromPairs bases (readPairs dictionary length length packed #[]).toList 0 []

/-- The last exponent of an augmented term stores its finite generator index. -/
def tagged {s n : ℕ} [NeZero n] (l : List (Term (s+1))) : List (Term s × Fin n) :=
  l.map fun t => (⟨t.coefficient, fun j => t.powers j.castSucc⟩, Fin.ofNat n (t.powers (Fin.last s)))

def attachTag {s n : ℕ} (item : Term s × Fin n) : Term (s+1) :=
  ⟨item.1.coefficient, Fin.snoc item.1.powers item.2.val⟩

/-- Appending the generator index as a final exponent preserves the entire ordered certificate. -/
theorem tagged_attach {s n : ℕ} [NeZero n] (l : List (Term s × Fin n)) : tagged (l.map attachTag) = l := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    obtain ⟨⟨c,p⟩,j⟩ := h
    simp only [tagged, List.map_cons, attachTag, Fin.snoc_castSucc, Fin.snoc_last] at ih ⊢
    rw [ih]
    have hj : Fin.ofNat n j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    rw [hj]

def same {s : ℕ} : List (Term s) → List (Term s) → Bool
  | [], [] => true
  | a::l,b::r => decide (a.coefficient=b.coefficient) &&
      (decide (∀ i, a.powers i=b.powers i) && same l r)
  | _, _ => false

/-- A successful componentwise comparison identifies the entire polynomial table. -/
theorem eq_of_same {s : ℕ} (l r : List (Term s)) (h : same l r = true) : l=r := by
  induction l generalizing r with
  | nil => cases r <;> simp_all [same]
  | cons a l ih =>
    cases r with
    | nil => simp [same] at h
    | cons b r =>
      simp only [same,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨hc,he,ht⟩ := h
      have hab : a=b := by
        cases a
        cases b
        congr 1
        exact funext he
      rw [hab,ih r ht]

end OMA.MDO4.SparseTermEncoding
