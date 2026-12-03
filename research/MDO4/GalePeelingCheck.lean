import MDO4.GaleWeightCheck

/-! Two additive exponent projections separate every nonempty subset of degree-ten monomials. -/
namespace OMA.MDO4.GalePeelingCheck

open GalePackedHomogeneous (SeparatesSubsets listRepeated listRepeated_of_collision)

variable {A B : Type*}

private def multiplicities [AddMonoid A] (a : A) (tail : ℕ → A → List A) : ℕ → A → List A
  | 0, base => [base]
  | d+1, base => tail (d+1) base ++ multiplicities a tail d (base+a)

private def enumerate [AddMonoid A] : List A → ℕ → A → List A
  | [], 0, base => [base]
  | [], _+1, _ => []
  | a::l, d, base => multiplicities a (enumerate l) d base

private theorem enumerate_zero [AddMonoid A] (l : List A) (base : A) :
    enumerate l 0 base = [base] := by cases l <;> rfl

private theorem enumerate_succ [AddMonoid A] (a : A) (l : List A) (d : ℕ) (base : A) :
    enumerate (a::l) (d+1) base = enumerate l (d+1) base ++ enumerate (a::l) d (base+a) := rfl

private theorem map_multiplicities [AddMonoid A] [AddMonoid B] (f : A →+ B) (a : A)
    (p : ℕ → A → List A) (q : ℕ → B → List B)
    (h : ∀ d base, (p d base).map f = q d (f base)) (d : ℕ) (base : A) :
    (multiplicities a p d base).map f = multiplicities (f a) q d (f base) := by
  induction d generalizing base with
  | zero => rfl
  | succ d ih => simp only [multiplicities, List.map_append, h, ih, map_add]

private theorem map_enumerate [AddMonoid A] [AddMonoid B] (f : A →+ B)
    (l : List A) (d : ℕ) (base : A) :
    (enumerate l d base).map f = enumerate (l.map f) d (f base) := by
  induction l generalizing d base with
  | nil => cases d <;> rfl
  | cons a l ih => exact map_multiplicities f a _ _ ih d base

private theorem mem_enumerate (xs : List A) (d : ℕ) (s base : Multiset A)
    (hd : s.card = d) (hs : ∀ a ∈ s, a ∈ xs) :
    base+s ∈ enumerate (xs.map fun a => ({a} : Multiset A)) d base := by
  classical
  induction d generalizing xs s base with
  | zero =>
    rw [Multiset.card_eq_zero.mp hd, add_zero, enumerate_zero]
    exact List.mem_singleton_self base
  | succ d ih =>
    induction xs with
    | nil =>
      obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < s.card)
      exact False.elim (List.not_mem_nil (hs a ha))
    | cons a xs ihxs =>
      rw [List.map_cons, enumerate_succ, List.mem_append]
      by_cases ha : a ∈ s
      · right
        have hc : (s.erase a).card = d := by
          simpa only [hd, Nat.pred_succ] using Multiset.card_erase_of_mem ha
        have h := ih (a::xs) (s.erase a) (base+{a}) hc
          (fun x hx => hs x (Multiset.mem_of_mem_erase hx))
        simpa only [List.map_cons, add_assoc, Multiset.singleton_add, Multiset.cons_erase ha] using h
      · left
        exact ihxs fun x hx =>
          (List.mem_cons.mp (hs x hx)).resolve_left (fun eq => ha (eq ▸ hx))

private abbrev Key := ℕ × ℕ

private def key {n : ℕ} (w : Fin 2 → Fin n → ℕ) : Multiset (Fin n) →+ Key where
  toFun s := ((s.map (w 0)).sum, (s.map (w 1)).sum)
  map_zero' := rfl
  map_add' a b := by simp only [Multiset.map_add, Multiset.sum_add, Prod.mk_add_mk]

private def labelled (n d : ℕ) : List (Multiset (Fin n)) :=
  enumerate ((List.finRange n).map fun a => ({a} : Multiset (Fin n))) d 0

private def keys {n : ℕ} (w : Fin 2 → Fin n → ℕ) (d : ℕ) : List Key :=
  enumerate ((List.finRange n).map fun i => (w 0 i, w 1 i)) d 0

private theorem labelled_keys {n : ℕ} (w : Fin 2 → Fin n → ℕ) (d : ℕ) :
    (labelled n d).map (key w) = keys w d := by
  rw [labelled, map_enumerate, map_zero, List.map_map, keys]
  congr 1

private def forceNat (x : ℕ) (f : ℕ → A) : A :=
  match x with
  | 0 => f 0
  | n+1 => f (n+1)

@[simp] private theorem forceNat_eq (x : ℕ) (f : ℕ → A) : forceNat x f = f x := by
  cases x <;> rfl

private def peel (f : A → Key) (xs : List A) : List A :=
  forceNat (listRepeated (xs.map fun x => (f x).1)) fun left =>
    forceNat (listRepeated (xs.map fun x => (f x).2)) fun right =>
      xs.filter fun x => left.testBit (f x).1 && right.testBit (f x).2

private theorem map_peel (f : A → Key) (xs : List A) :
    (peel f xs).map f = peel id (xs.map f) := by
  simp only [peel, forceNat_eq, List.filter_map, List.map_map, Function.comp_def, id_eq]

private def peelAll (f : A → Key) : ℕ → List A → List A
  | 0, xs => xs
  | rounds+1, xs => peelAll f rounds (peel f xs)

private theorem map_peelAll (f : A → Key) (rounds : ℕ) (xs : List A) :
    (peelAll f rounds xs).map f = peelAll id rounds (xs.map f) := by
  induction rounds generalizing xs with
  | zero => rfl
  | succ rounds ih => rw [peelAll, ih, map_peel, peelAll]

private theorem peel_preserves (f : A → Key) (S : Finset A)
    (left : ∀ a ∈ S, ∃ b ∈ S, b ≠ a ∧ (f b).1 = (f a).1)
    (right : ∀ a ∈ S, ∃ b ∈ S, b ≠ a ∧ (f b).2 = (f a).2)
    (rounds : ℕ) (xs : List A) (h : ∀ a ∈ S, a ∈ xs) :
    ∀ a ∈ S, a ∈ peelAll f rounds xs := by
  induction rounds generalizing xs with
  | zero => exact h
  | succ rounds ih =>
    apply ih
    intro a ha
    obtain ⟨b,hb,hne,hkey⟩ := left a ha
    obtain ⟨c,hc,hne',hkey'⟩ := right a ha
    simpa only [peel, forceNat_eq, List.mem_filter, Bool.and_eq_true] using
      ⟨h a ha, listRepeated_of_collision (fun x => (f x).1) xs (h a ha) (h b hb) hne hkey,
        listRepeated_of_collision (fun x => (f x).2) xs (h a ha) (h c hc) hne' hkey'⟩

private theorem separates_of_empty {n : ℕ} (w : Fin 2 → Fin n → ℕ) (d rounds : ℕ)
    (h : peelAll id rounds (keys w d) = []) : SeparatesSubsets w d := by
  classical
  intro S hd hnonempty
  by_contra hn
  have coll (a : Multiset (Fin n)) (ha : a ∈ S) (j : Fin 2) :
      ∃ b ∈ S, b ≠ a ∧ (b.map (w j)).sum = (a.map (w j)).sum := by
    by_contra hb
    apply hn
    refine ⟨a,ha,j,?_⟩
    intro b hs hk
    by_contra ne
    exact hb ⟨b,hs,ne,hk⟩
  obtain ⟨a,ha⟩ := hnonempty
  have hin := peel_preserves (key w) S (fun a ha => coll a ha 0) (fun a ha => coll a ha 1)
    rounds (labelled n d) (fun a ha => by
      simpa only [labelled, zero_add] using
        mem_enumerate (List.finRange n) d a 0 (hd a ha) (fun i _ => List.mem_finRange i)) a ha
  have hmap : key w a ∈ (peelAll (key w) rounds (labelled n d)).map (key w) :=
    List.mem_map.mpr ⟨a,hin,rfl⟩
  rw [map_peelAll, labelled_keys, h] at hmap
  exact List.not_mem_nil hmap

/-- Small exponent weights whose two projections admit successive elimination. -/
def weights : Fin 2 → Fin 7 → ℕ :=
  ![![1181,1476,331,1026,167,636,0], ![678,1142,788,1186,773,1354,0]]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem empty_after_peeling : peelAll id 10 (keys weights 10) = [] := by
  decide +kernel

/-- The two rows separate every nonempty set of homogeneous degree-ten monomials. -/
theorem separatesSubsets : SeparatesSubsets weights 10 :=
  separates_of_empty weights 10 10 empty_after_peeling

end OMA.MDO4.GalePeelingCheck
