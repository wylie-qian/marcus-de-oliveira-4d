import MDO4.GaleMatchingCoordinates

/-! Matching rectangles expressed in the fourteen real score coordinates. -/
namespace OMA.MDO4.GaleScoreRectangle

open GaleMatchingCoordinates (Edge Matching matching extend bracketProduct bracketProduct_perm)
open PairedMatchingDiscriminant (Four bracket firstPair secondPair rectangle)

private def orient (e : Edge) : Edge := if e.1 ≤ e.2 then e else e.swap

private def edgeSign (e : Edge) : ℤ := if e.1 ≤ e.2 then 1 else -1

private def direction (m : Matching) : ℤ := (m.map edgeSign).prod

private def edgeVertices (e : Edge) : List (Fin 8) := [e.1, e.2]

private def endpoints (m : Matching) : List (Fin 8) := m.flatMap edgeVertices

private theorem orient_order (e : Edge) : (orient e).1 ≤ (orient e).2 := by
  unfold orient
  split
  · assumption
  · exact le_of_lt (lt_of_not_ge ‹_›)

private theorem orient_endpoints (m : Matching) : (endpoints (m.map orient)).Perm (endpoints m) := by
  simp only [endpoints, List.flatMap_map]
  apply List.Perm.flatMap_left
  intro e _
  rcases e with ⟨a,b⟩
  by_cases h : a ≤ b
  · simp [orient, h]
  · simpa [orient, h, edgeVertices] using (List.Perm.swap a b [] : [b,a].Perm [a,b])

private def enumerate : ℕ → List (Fin 8) → List Matching
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, a :: tail =>
    tail.flatMap fun b => (enumerate n (tail.erase b)).map fun m => (a,b) :: m

/-- The first remaining vertex can be paired with its partner, then both may be deleted. -/
private theorem exists_enumerated (n : ℕ) (l : List (Fin 8)) (m : Matching)
    (hs : l.Pairwise (· ≤ ·)) (hord : ∀ e ∈ m, e.1 ≤ e.2)
    (hlen : m.length = n) (hm : (endpoints m).Perm l) :
    ∃ k ∈ enumerate n l, m.Perm k := by
  induction n generalizing l m with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hlen
    exact ⟨[], by simp [enumerate], List.Perm.refl _⟩
  | succ n ih =>
    cases l with
    | nil =>
      cases m with
      | nil => simp at hlen
      | cons e ms =>
        have h : e.1 ∈ endpoints (e :: ms) := by simp [endpoints, edgeVertices]
        exact False.elim (by simpa using hm.mem_iff.mp h)
    | cons a tail =>
      obtain ⟨e, he, ha⟩ := List.mem_flatMap.mp (hm.mem_iff.mpr (List.mem_cons_self (a := a)))
      have hfirstMem : e.1 ∈ a :: tail :=
        hm.mem_iff.mp (List.mem_flatMap.mpr ⟨e, he, by simp [edgeVertices]⟩)
      have hle : a ≤ e.1 := by
        rcases List.mem_cons.mp hfirstMem with h | h
        · exact h.ge
        · exact (List.pairwise_cons.mp hs).1 _ h
      have hfirst : e.1 = a := by
        have ha' : a = e.1 ∨ a = e.2 := by simpa [edgeVertices] using ha
        rcases ha' with h | h
        · exact h.symm
        · exact le_antisymm (by rw [h]; exact hord e he) hle
      let ms := m.erase e
      have hremove : m.Perm (e :: ms) := List.perm_cons_erase he
      have htail : (e.2 :: endpoints ms).Perm tail := by
        apply List.Perm.cons_inv (a := a)
        simpa [endpoints, edgeVertices, hfirst] using (hremove.flatMap_right edgeVertices).symm.trans hm
      have hb : e.2 ∈ tail := htail.mem_iff.mp List.mem_cons_self
      have hremainder : (endpoints ms).Perm (tail.erase e.2) :=
        List.Perm.cons_inv (htail.trans (List.perm_cons_erase hb))
      have hlen' : ms.length = n := by
        have heq := hremove.length_eq
        simp only [List.length_cons, hlen] at heq
        omega
      have hord' : ∀ f ∈ ms, f.1 ≤ f.2 := fun f hf => hord f (List.erase_sublist.subset hf)
      obtain ⟨k,hk,hperm⟩ := ih _ ms
        ((List.pairwise_cons.mp hs).2.sublist List.erase_sublist) hord' hlen' hremainder
      refine ⟨(a,e.2) :: k, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨e.2, hb, List.mem_map.mpr ⟨k, hk, rfl⟩⟩
      · rw [← (show e = (a,e.2) from Prod.ext hfirst rfl)]
        exact hremove.trans (hperm.cons _)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 40000000 in
private theorem enumerate_matchings : enumerate 4 (List.finRange 8) = List.ofFn matching := by
  decide +kernel

private theorem matching_of_cover (m : Matching) (hlen : m.length = 4)
    (hm : (endpoints m).Perm (List.finRange 8)) :
    ∃ j, (m.map orient).Perm (matching j) := by
  have hord : ∀ e ∈ m.map orient, e.1 ≤ e.2 := by
    intro e he
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp he
    exact orient_order f
  have hs : (List.finRange 8).Pairwise (· ≤ ·) := by decide +kernel
  obtain ⟨k,hk,hperm⟩ := exists_enumerated 4 _ _ hs hord (by simp [hlen]) ((orient_endpoints m).trans hm)
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (enumerate_matchings ▸ hk)
  exact ⟨j,hperm⟩

private def matchingIndex (m : Matching) : Option (Fin 105) :=
  (List.finRange 105).find? fun j => (m.map orient).isPerm (matching j)

/-- Evaluate the signed matching represented by the four oriented edges. -/
def scoreProduct {K : Type*} [CommRing K] (x : Fin 14 → K) (m : Matching) : K :=
  (direction m : K) * ((matchingIndex m).map (extend x)).getD 0

private theorem bracket_orient {K : Type*} [CommRing K] (P : Fin 8 → Fin 2 → K) (e : Edge) :
    bracket P e.1 e.2 = (edgeSign e : K) * bracket P (orient e).1 (orient e).2 := by
  rcases e with ⟨a,b⟩
  by_cases h : a ≤ b
  · simp [edgeSign, orient, h]
  · simp [edgeSign, orient, h, bracket]
    ring

private theorem bracketProduct_orient {K : Type*} [CommRing K] (P : Fin 8 → Fin 2 → K) (m : Matching) :
    bracketProduct P m = (direction m : K) * bracketProduct P (m.map orient) := by
  induction m with
  | nil => simp [direction, bracketProduct]
  | cons e m ih =>
    change bracket P e.1 e.2 * bracketProduct P m =
      ((edgeSign e * direction m : ℤ) : K) *
        (bracket P (orient e).1 (orient e).2 * bracketProduct P (m.map orient))
    rw [bracket_orient P e, ih, Int.cast_mul]
    ring

private theorem scoreProduct_eq (x : Fin 14 → ℝ) (P : Fin 8 → Fin 2 → ℂ)
    (hP : ∀ j, (bracketProduct P (matching j)).re = extend x j)
    (m : Matching) (hlen : m.length = 4) (hm : (endpoints m).Perm (List.finRange 8)) :
    scoreProduct x m = (bracketProduct P m).re := by
  obtain ⟨j0, hj0⟩ := matching_of_cover m hlen hm
  have hsome : (matchingIndex m).isSome :=
    List.find?_isSome.mpr ⟨j0, List.mem_finRange _, List.isPerm_iff.mpr hj0⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
  have htest := List.find?_some (p := fun k : Fin 105 => (m.map orient).isPerm (matching k)) hj
  have hperm : (m.map orient).Perm (matching j) := List.isPerm_iff.mp htest
  rw [scoreProduct, hj, bracketProduct_orient, bracketProduct_perm P hperm]
  simp only [Option.map_some, Option.getD_some, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, hP j]

private def pairs (I : Four (Fin 8)) (second : Bool) : Matching :=
  if second then [(I 0,I 2),(I 1,I 3)] else [(I 0,I 1),(I 2,I 3)]

private def edges (I J : Four (Fin 8)) (s t : Bool) : Matching := pairs I s ++ pairs J t

private theorem pairs_permutation (I : Four (Fin 8)) (s : Bool) :
    (endpoints (pairs I s)).Perm (List.ofFn I) := by
  cases s
  · simp [endpoints, edgeVertices, pairs, List.ofFn_succ]
  · simpa [endpoints, edgeVertices, pairs, List.ofFn_succ] using
      (List.Perm.swap (I 1) (I 2) [I 3]).cons (I 0)

private theorem edges_cover (I J : Four (Fin 8)) (h : Function.Surjective (Fin.append I J))
    (s t : Bool) : (endpoints (edges I J s t)).Perm (List.finRange 8) := by
  have h0 : (List.ofFn (Fin.append I J)).Perm (List.finRange 8) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr
      (Finite.injective_iff_surjective.mpr h)) (List.nodup_finRange _)).mpr ?_
    intro i
    simpa only [List.mem_ofFn, List.mem_finRange, iff_true] using h i
  have happ : List.ofFn (Fin.append I J) = List.ofFn I ++ List.ofFn J := by
    simp only [List.ofFn_add, Fin.append_left', Fin.append_right]
  rw [happ] at h0
  simpa only [endpoints, edges, List.flatMap_append] using
    ((pairs_permutation I s).append (pairs_permutation J t)).trans h0

private theorem bracketProduct_edges (P : Fin 8 → Fin 2 → ℂ) (I J : Four (Fin 8)) (s t : Bool) :
    bracketProduct P (edges I J s t) =
      (if s then secondPair P I else firstPair P I) *
        (if t then secondPair P J else firstPair P J) := by
  cases s <;> cases t <;> simp [bracketProduct, edges, pairs, firstPair, secondPair, mul_assoc]

/-- The reverse determinant of the four extended scores for an ordered pair of quadruples. -/
def scoreRectangle {K : Type*} [CommRing K] (x : Fin 14 → K) (I J : Four (Fin 8)) : K :=
  scoreProduct x (edges I J false true) * scoreProduct x (edges I J true false) -
    scoreProduct x (edges I J false false) * scoreProduct x (edges I J true true)

private theorem scoreProduct_smul {K : Type*} [CommRing K] (a : K) (x : Fin 14 → K) (m : Matching) :
    scoreProduct (a • x) m = a * scoreProduct x m := by
  have he (j : Fin 105) : extend (a • x) j = a * extend x j := by
    simp only [extend, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  cases h : matchingIndex m with
  | none => simp [scoreProduct, h]
  | some j =>
    simp only [scoreProduct, h, Option.map_some, Option.getD_some, he]
    ring

/-- The rectangle is homogeneous of degree two in the real matching scores. -/
theorem scoreRectangle_smul {K : Type*} [CommRing K] (a : K) (x : Fin 14 → K)
    (I J : Four (Fin 8)) : scoreRectangle (a • x) I J = a^2 * scoreRectangle x I J := by
  simp only [scoreRectangle, scoreProduct_smul]
  ring

/-- A common binary point array realizes every covering rectangle of a real rank-two score. -/
theorem exists_score_rectangles (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2)
    {x : Fin 14 → ℝ} (hx : (fun i => (SpectralCubic.coordinates A i).re) = x) :
    ∃ P : Fin 8 → Fin 2 → ℂ, ∀ I J : Four (Fin 8), Function.Surjective (Fin.append I J) →
      scoreRectangle x I J = rectangle P I J := by
  obtain ⟨P, hP⟩ := GaleMatchingCoordinates.exists_bracket_products A hA
  rw [hx] at hP
  refine ⟨P, fun I J h => ?_⟩
  have hs (s t : Bool) : scoreProduct x (edges I J s t) =
      ((if s then secondPair P I else firstPair P I) *
        (if t then secondPair P J else firstPair P J)).re := by
    rw [scoreProduct_eq x P hP _ (by cases s <;> cases t <;> rfl) (edges_cover I J h s t),
      bracketProduct_edges]
  simp [scoreRectangle, rectangle, hs]

/-- The same score rectangles are products of the complementary geometric volumes. -/
theorem exists_score_volume_products (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2)
    {x : Fin 14 → ℝ} (hx : (fun i => (SpectralCubic.coordinates A i).re) = x) :
    ∃ P : Fin 8 → Fin 2 → ℂ, ∀ I J : Four (Fin 8), Function.Surjective (Fin.append I J) →
      scoreRectangle x I J = PairedMatchingDiscriminant.volume P I * PairedMatchingDiscriminant.volume P J := by
  obtain ⟨P,hP⟩ := exists_score_rectangles A hA hx
  exact ⟨P, fun I J h => (hP I J h).trans (PairedMatchingDiscriminant.rectangle_eq_volume P I J)⟩

end OMA.MDO4.GaleScoreRectangle
