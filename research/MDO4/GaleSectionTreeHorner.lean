import MDO4.SectionTree

/-! Horner evaluation for the packed coefficient trees used by the matching sections. -/
namespace OMA.MDO4.GaleSectionTreeHorner

open SectionPolynomial (Term value mass)
open SectionTree (Level child coefficient collect)
open scoped BigOperators

private def prepend {n : ℕ} (digit : ℕ) (t : Term n) : Term (n+1) :=
  ⟨t.coefficient, Fin.cons digit t.powers⟩

private def attach {s d : ℕ} (address : ℕ) (t : Term d) : Term s :=
  ⟨t.coefficient, fun i =>
    if h : s-d ≤ i.val then t.powers ⟨i.val-(s-d), by have := i.isLt; omega⟩
    else (address >>> (2*(s-d-1-i.val))) % 4⟩

private theorem attach_prepend {s d a digit : ℕ} (hd : d<s) (hi : digit<4) (t : Term d) :
    (attach (4*a+digit) t : Term s) = attach a (prepend digit t) := by
  change Term.mk t.coefficient _ = Term.mk t.coefficient _
  congr 1
  funext i
  have his := i.isLt
  let p := s-(d+1)
  have hp : s-d = p+1 := by dsimp [p]; omega
  by_cases hpre : i.val<p
  · have ho : ¬ s-d ≤ i.val := by omega
    have hn : ¬ s-(d+1) ≤ i.val := by omega
    simp only [dif_neg ho, dif_neg hn]
    have hs : 2*(s-d-1-i.val) = 2+2*(s-(d+1)-1-i.val) := by omega
    rw [hs, Nat.shiftRight_add]
    have he : (4*a+digit) >>> 2 = a := by
      rw [Nat.shiftRight_eq_div_pow]
      change (4*a+digit)/4 = a
      omega
    rw [he]
  · by_cases hmid : i.val=p
    · have ho : ¬ s-d ≤ i.val := by omega
      have hn : s-(d+1) ≤ i.val := by omega
      have hs : 2*(s-d-1-i.val)=0 := by omega
      simp only [dif_neg ho, dif_pos hn, prepend, hs, Nat.shiftRight_zero]
      have he : (⟨i.val-(s-(d+1)), by omega⟩ : Fin (d+1)) = 0 := by
        apply Fin.ext
        change i.val-(s-(d+1)) = 0
        omega
      rw [he, Fin.cons_zero]
      omega
    · have ho : s-d ≤ i.val := by omega
      have hn : s-(d+1) ≤ i.val := by omega
      simp only [dif_pos ho, dif_pos hn, prepend]
      have he : (⟨i.val-(s-(d+1)), by omega⟩ : Fin (d+1)) =
          (⟨i.val-(s-d), by omega⟩ : Fin d).succ := Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [he, Fin.cons_succ]

private def branches {d : ℕ} (a b c e : List (Term d)) : List (Term (d+1)) :=
  a.map (prepend 0) ++ b.map (prepend 1) ++ c.map (prepend 2) ++ e.map (prepend 3)

private def relative (levels : Array Level) : (d : ℕ) → ℕ → List (Term d)
  | 0, node => if node=0 then [] else [⟨coefficient node, Fin.elim0⟩]
  | d+1, node =>
    if node=0 then [] else
      let level := levels[d]?.getD ⟨0, #[]⟩
      let next digit := relative levels d (child level node digit)
      branches (next 0) (next 1) (next 2) (next 3)

private theorem collect_eq {s : ℕ} (levels : Array Level) (d node a : ℕ) (tail : List (Term s))
    (hd : d ≤ s) : collect levels d node a tail = (relative levels d node).map (attach a) ++ tail := by
  induction d generalizing node a tail with
  | zero =>
    by_cases h : node=0
    · simp [collect, relative, h]
    · have eqn (i : Fin s) : ¬ s ≤ i.val := Nat.not_le_of_lt i.isLt
      simp [collect, relative, attach, h, eqn]
  | succ d ih =>
    by_cases h : node=0
    · simp [collect, relative, h]
    · simp only [collect, relative, h, if_false, branches, List.map_append, List.map_map]
      have hd' : d<s := by omega
      have hattach (digit : ℕ) (hn : digit < 4) :
          (attach (4*a+digit) : Term d → Term s) = fun t => attach a (prepend digit t) :=
        funext (attach_prepend hd' hn)
      simp only [ih _ _ _ (by omega : d ≤ s), List.append_assoc, Function.comp_def,
        hattach 0 (by decide), hattach 1 (by decide), hattach 2 (by decide), hattach 3 (by decide)]

private theorem relative_eq (s : ℕ) (levels : Array Level) (root : ℕ) :
    relative levels s root = SectionTree.terms s levels root := by
  rw [SectionTree.terms, collect_eq _ _ _ _ _ le_rfl, List.append_nil]
  have ha (t : Term s) : (attach 0 t : Term s) = t := by
    cases t with
    | mk c powers =>
      change Term.mk c _ = Term.mk c powers
      congr 1
      funext i
      simp
  rw [show attach 0 = (id : Term s → Term s) from funext ha, List.map_id]

private def withNat {A : Type*} (n : ℕ) (f : ℕ → A) : A :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

private theorem withNat_eq {A : Type*} (n : ℕ) (f : ℕ → A) : withNat n f = f n := by
  cases n <;> rfl

-- All four children of a node lie in the same chunk of thirty-two entries.
private def childWord (level : Level) (node : ℕ) : ℕ :=
  let index := node-1
  (level.chunks[index / 8]?.getD 0) >>> (level.width * (4*(index % 8)))

private def readChild (width word digit : ℕ) : ℕ := (word >>> (width*digit)) % 2^width

private theorem readChild_eq (level : Level) (node digit : ℕ) (hd : digit<4) :
    readChild level.width (childWord level node) digit = child level node digit := by
  unfold readChild childWord child
  dsimp only
  have hi : (4*(node-1)+digit)/32 = (node-1)/8 := by omega
  have hm : (4*(node-1)+digit)%32 = 4*((node-1)%8)+digit := by omega
  rw [hi, hm, Nat.mul_add, Nat.shiftRight_add]

private def fold {A : Type*} (zero : A) (leaf : ℤ → A)
    (join : ℕ → A → A → A → A → A) (levels : Array Level) : ℕ → ℕ → A
  | 0, node => if node=0 then zero else leaf (coefficient node)
  | d+1, node =>
    if node=0 then zero else
      let level := levels[d]?.getD ⟨0, #[]⟩
      withNat (childWord level node) fun word =>
        let next digit := fold zero leaf join levels d (readChild level.width word digit)
        join d (next 0) (next 1) (next 2) (next 3)

private theorem fold_eq {A : Type*} (s : ℕ) (zero : A) (leaf : ℤ → A)
    (join : ℕ → A → A → A → A → A) (levels : Array Level) (meaning : ∀ d, List (Term d) → A)
    (hz : ∀ d, meaning d [] = zero)
    (hl : ∀ c, meaning 0 [⟨c, Fin.elim0⟩] = leaf c)
    (hj : ∀ d<s, ∀ a b c e, meaning (d+1) (branches a b c e) =
      join d (meaning d a) (meaning d b) (meaning d c) (meaning d e))
    (d node : ℕ) (hd : d ≤ s) : fold zero leaf join levels d node = meaning d (relative levels d node) := by
  induction d generalizing node with
  | zero => by_cases h : node=0 <;> simp [fold, relative, h, hz, hl]
  | succ d ih =>
    by_cases h : node=0
    · simp [fold, relative, h, hz]
    · rw [fold, relative, if_neg h, if_neg h, withNat_eq, hj d (by omega)]
      simp only [readChild_eq _ _ _ (by decide : 0<4), readChild_eq _ _ _ (by decide : 1<4),
        readChild_eq _ _ _ (by decide : 2<4), readChild_eq _ _ _ (by decide : 3<4), ih _ (by omega : d ≤ s)]

private theorem value_append {d : ℕ} (x : Fin d → ℤ) (a b : List (Term d)) :
    value x (a++b) = value x a+value x b := by
  induction a with
  | nil => simp [value]
  | cons t a ih => simp [value, ih, add_assoc]

private theorem value_prepend {d : ℕ} (x : Fin (d+1) → ℤ) (k : ℕ) (a : List (Term d)) :
    value x (a.map (prepend k)) = x 0^k * value (x ∘ Fin.succ) a := by
  induction a with
  | nil => simp [value]
  | cons t a ih =>
    rw [List.map_cons, value, ih, value, Fin.prod_univ_succ]
    simp only [prepend, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Int.cast_id]
    ring

private def horner (shift : ℕ) (a b c e : ℤ) : ℤ :=
  a+((b+((c+(e <<< shift)) <<< shift)) <<< shift)

/-- Evaluate directly at powers of two, shifting the four children at each level. -/
def eval (s : ℕ) (shifts : ℕ → ℕ) (levels : Array Level) (root : ℕ) : ℤ :=
  fold 0 id (fun depth => horner (shifts (s-1-depth))) levels s root

theorem eval_eq (s : ℕ) (shifts : ℕ → ℕ) (levels : Array Level) (root : ℕ) :
    eval s shifts levels root =
      value (fun i : Fin s => (2:ℤ)^shifts i.val) (SectionTree.terms s levels root) := by
  let x (d : ℕ) (i : Fin d) : ℤ := 2^shifts (s-d+i.val)
  have step (d : ℕ) (hd : d<s) (a b c e : List (Term d)) :
      value (x (d+1)) (branches a b c e) =
        horner (shifts (s-1-d)) (value (x d) a) (value (x d) b) (value (x d) c) (value (x d) e) := by
    have hidx : s-(d+1) = s-1-d := by omega
    have htail : x (d+1) ∘ Fin.succ = x d := by
      funext i
      have hi : s-(d+1)+(i.succ).val = s-d+i.val := by simp only [Fin.val_succ]; omega
      simp only [x, Function.comp_apply, hi]
    have hhead : x (d+1) 0 = (2:ℤ)^shifts (s-1-d) := by simp [x, hidx]
    simp only [branches, value_append, value_prepend, hhead, htail, horner, Int.shiftLeft_eq]
    ring
  have he := fold_eq s (0:ℤ) id (fun depth => horner (shifts (s-1-depth))) levels
    (fun d => value (x d)) (fun _ => rfl) (by intro c; simp [value]) step s root le_rfl
  simpa [eval, x, relative_eq] using he

private def degreeCode {d : ℕ} : List (Term d) → ℕ
  | [] => 0
  | t :: l => max (1 + ∑ i, t.powers i) (degreeCode l)

private def raise (k d : ℕ) : ℕ := if d = 0 then 0 else k+d

@[simp] private theorem raise_zero (d : ℕ) : raise 0 d = d := by
  by_cases h : d = 0 <;> simp [raise, h]

private theorem raise_mono (k : ℕ) : Monotone (raise k) := by
  intro a b hab
  by_cases ha : a=0
  · simp [raise, ha]
  · have hb : b ≠ 0 := by omega
    simpa [raise, ha, hb] using Nat.add_le_add_left hab k

private theorem degreeCode_append {d : ℕ} (a b : List (Term d)) :
    degreeCode (a++b) = max (degreeCode a) (degreeCode b) := by
  induction a with
  | nil => simp [degreeCode]
  | cons t a ih => simp [degreeCode, ih, max_assoc]

private theorem degreeCode_prepend {d : ℕ} (a : List (Term d)) (k : ℕ) :
    degreeCode (a.map (prepend k)) = raise k (degreeCode a) := by
  induction a with
  | nil => simp [degreeCode, raise]
  | cons t a ih =>
    simp only [List.map_cons, degreeCode, Fin.sum_univ_succ, prepend, Fin.cons_zero, Fin.cons_succ,
      ih, (raise_mono k).map_max]
    congr 1
    simp [raise, add_comm, add_assoc]

private theorem degreeCode_le {d : ℕ} (l : List (Term d)) (r : ℕ) :
    degreeCode l ≤ r ↔ ∀ t ∈ l, 1+∑ i, t.powers i ≤ r := by
  induction l with
  | nil => simp [degreeCode]
  | cons t l ih => simp [degreeCode, ih]

private theorem mass_append {d : ℕ} (a b : List (Term d)) : mass (a++b) = mass a+mass b := by
  induction a with
  | nil => simp [mass]
  | cons t a ih => simp [mass, ih, add_assoc]

private theorem mass_prepend {d : ℕ} (a : List (Term d)) (k : ℕ) :
    mass (a.map (prepend k)) = mass a := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [mass, prepend, ih]

private def measureJoin (a b c e : ℕ × ℕ) : ℕ × ℕ :=
  (a.1+b.1+c.1+e.1, max a.2 (max (raise 1 b.2) (max (raise 2 c.2) (raise 3 e.2))))

/-- The coefficient mass and one plus the largest total degree, with zero for an empty tree. -/
def measure (s : ℕ) (levels : Array Level) (root : ℕ) : ℕ × ℕ :=
  fold (0,0) (fun c => (c.natAbs,1)) (fun _ => measureJoin) levels s root

private theorem measure_eq (s : ℕ) (levels : Array Level) (root : ℕ) :
    measure s levels root =
      (mass (SectionTree.terms s levels root), degreeCode (SectionTree.terms s levels root)) := by
  rw [← relative_eq, measure]
  apply fold_eq s _ _ _ _ (fun d l => (mass l, degreeCode l))
  · intro d
    rfl
  · intro c
    simp [mass, degreeCode]
  · intro d hd a b c e
    simp [branches, measureJoin, mass_append, mass_prepend, degreeCode_append, degreeCode_prepend,
      add_assoc]
  · exact le_rfl

theorem measure_mass (s : ℕ) (levels : Array Level) (root : ℕ) :
    (measure s levels root).1 = mass (SectionTree.terms s levels root) := by
  rw [measure_eq]

theorem measure_degree_le (s : ℕ) (levels : Array Level) (root r : ℕ) :
    (measure s levels root).2 ≤ r+1 ↔ ∀ t ∈ SectionTree.terms s levels root, ∑ i, t.powers i ≤ r := by
  rw [measure_eq]
  change degreeCode (SectionTree.terms s levels root) ≤ r+1 ↔ _
  rw [degreeCode_le]
  constructor <;> intro h t ht <;> have hh := h t ht <;> omega

end OMA.MDO4.GaleSectionTreeHorner
