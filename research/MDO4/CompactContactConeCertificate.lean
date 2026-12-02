import MDO4.CompactContactConeSupport
import MDO4.CompactContactConeData

/-! Decode cone stages and verify paired support containment by integer masks. -/
namespace OMA.MDO4.CompactContactConeCertificate

open scoped BigOperators NNReal
open BlockGapCoordinates (K interpolation interpolate_basis)
open SpectralMatching (basisIndex)
open CompactContactConeData (Word initialCode increments cut)
open CompactContactConeSupport (Feasible Supported cut_by_support)

private abbrev Space := Fin 24 → ℝ

def entry (r : Word) (i : Fin 24) : ℤ := ((r >>> (3*i.val)) &&& 7 : ℕ) - (2 : ℤ)

private def decode : ℕ → Word → List Word
  | 0, _ => []
  | n+1, r => (r &&& (2^72-1)) :: decode n (r >>> 72)

def cutAt (n : ℕ) : Fin 24 := if h : n < 10 then cut ⟨n,h⟩ else 0

def active : ℕ → Finset (Fin 24)
  | 0 => Finset.univ.image basisIndex
  | n+1 => insert (cutAt n) (active n)

private def extra (n : ℕ) : List Word :=
  if h : n < 10 then let (length,data) := increments ⟨n,h⟩; decode length data else []

def rays : ℕ → List Word
  | 0 => decode 14 initialCode
  | n+1 => ((rays n).filter fun r => decide (0 ≤ entry r (cutAt n))) ++ extra n

def real (r : Word) : Space := fun p => entry r p

def family (n : ℕ) (i : Fin (rays n).length) : Space := real ((rays n).get i)

def eval (i : Fin 24) : Space →ₗ[ℝ] ℝ := LinearMap.proj i

private def inSpace (r : Word) : Bool := (List.finRange 24).all fun p =>
  SpectralCubic.interpolate (fun i => entry r (basisIndex i)) p == entry r p

private def valid (s : Finset (Fin 24)) (r : Word) : Bool :=
  (inSpace r && ((List.finRange 24).all fun p => decide (p ∈ s → 0 ≤ entry r p))) &&
    ((List.finRange 24).any fun p => decide (p ∈ s ∧ 0 < entry r p))

def checkStage (n : ℕ) : Bool := (rays n).all (valid (active n))

private theorem real_in_K (r : Word) (h : inSpace r = true) : real r ∈ K := by
  refine ⟨fun i => real r (basisIndex i),?_⟩
  funext p
  have hcast : interpolation (fun i => real r (basisIndex i)) p =
      ((SpectralCubic.interpolate (K := ℤ) (fun i => entry r (basisIndex i)) p : ℤ) : ℝ) := by
    fin_cases p <;> simp [interpolation,real,SpectralCubic.interpolate]
  rw [hcast]
  exact congrArg (fun z : ℤ => (z : ℝ)) (beq_iff_eq.mp (List.all_eq_true.mp h p (List.mem_finRange p)))

theorem stage_valid (n : ℕ) (h : checkStage n = true) (i : Fin (rays n).length) :
    family n i ∈ K ∧ Feasible eval (active n) (family n i) ∧
      ∃ p ∈ active n, 0 < eval p (family n i) := by
  have hv := List.all_eq_true.mp h _ (List.get_mem (rays n) i)
  simp only [valid,Bool.and_eq_true] at hv
  obtain ⟨⟨hK,hn⟩,hp⟩ := hv
  refine ⟨real_in_K _ hK,fun p hs => ?_,?_⟩
  · have he := (of_decide_eq_true (List.all_eq_true.mp hn p (List.mem_finRange p))) hs
    change 0 ≤ ((entry ((rays n).get i) p : ℤ) : ℝ)
    exact_mod_cast he
  · obtain ⟨p,_,hv⟩ := List.any_eq_true.mp hp
    obtain ⟨hm,hp⟩ := of_decide_eq_true hv
    refine ⟨p,hm,?_⟩
    change 0 < ((entry ((rays n).get i) p : ℤ) : ℝ)
    exact_mod_cast hp

private def mask (s : Finset (Fin 24)) (r : Word) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn fun p : Fin 24 => decide (p ∈ s ∧ 0 < entry r p))).toNat

private theorem mask_bit (s : Finset (Fin 24)) (r : Word) (p : Fin 24) :
    (mask s r).testBit p.val = true ↔ p ∈ s ∧ 0 < entry r p := by
  have hp : p.val < (List.ofFn fun q : Fin 24 => decide (q ∈ s ∧ 0 < entry r q)).length := by simp
  rw [mask,BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem _ _ hp,List.getElem_ofFn]
  simp only [decide_eq_true_eq]

private def contained (x y : ℕ) : Bool := (x &&& y) == x

private theorem contained_bit {x y p : ℕ} (h : contained x y = true) (hp : x.testBit p = true) :
    y.testBit p = true := by
  have he := congrArg (fun z : ℕ => z.testBit p) (beq_iff_eq.mp (show ((x &&& y) == x) = true from h))
  simpa only [Nat.testBit_and,hp,Bool.true_and] using he

private def cached {α : Type*} (k : List ℕ → α) : List ℕ → α
  | [] => k []
  | a::l => match a with
    | 0 => cached (fun t => k (0::t)) l
    | n+1 => cached (fun t => k ((n+1)::t)) l

private theorem cached_eq {α : Type*} (k : List ℕ → α) (l : List ℕ) : cached k l = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a t ih => cases a <;> simp [cached,ih]

private def positive (n : ℕ) := (rays n).filter fun r => decide (0 < entry r (cutAt n))
private def negative (n : ℕ) := (rays n).filter fun r => decide (entry r (cutAt n) < 0)

/-- Each opposite-sign pair must contain a post-cut positive support in its union. -/
def checkCross (n : ℕ) : Bool :=
  cached (fun after =>
    cached (fun pos => cached (fun neg => pos.all fun a => neg.all fun b =>
      after.any fun m => contained m (a ||| b)) ((negative n).map (mask (active n))))
      ((positive n).map (mask (active n)))) ((rays (n+1)).map (mask (active (n+1))))

private theorem cross_cover (n : ℕ) (h : checkCross n = true) (a b : Fin (rays n).length)
    (ha : 0 < eval (cutAt n) (family n a)) (hb : eval (cutAt n) (family n b) < 0) :
    ∃ j : Fin (rays (n+1)).length, ∀ q ∈ active (n+1), 0 < eval q (family (n+1) j) →
      q ∈ active n ∧ (0 < eval q (family n a) ∨ 0 < eval q (family n b)) := by
  let u := (rays n).get a
  let v := (rays n).get b
  change (0 : ℝ) < (entry u (cutAt n) : ℝ) at ha
  change (entry v (cutAt n) : ℝ) < 0 at hb
  have hapos : 0 < entry u (cutAt n) := by exact_mod_cast ha
  have hbneg : entry v (cutAt n) < 0 := by exact_mod_cast hb
  have hu : mask (active n) u ∈ (positive n).map (mask (active n)) := List.mem_map.mpr
    ⟨u,List.mem_filter.mpr ⟨List.get_mem _ a,decide_eq_true hapos⟩,rfl⟩
  have hv : mask (active n) v ∈ (negative n).map (mask (active n)) := List.mem_map.mpr
    ⟨v,List.mem_filter.mpr ⟨List.get_mem _ b,decide_eq_true hbneg⟩,rfl⟩
  simp only [checkCross,cached_eq] at h
  have he := List.all_eq_true.mp (List.all_eq_true.mp h _ hu) _ hv
  obtain ⟨m,hm,hset⟩ := List.any_eq_true.mp he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hr
  subst r
  refine ⟨j,?_⟩
  intro q hq hp
  change (0 : ℝ) < (entry ((rays (n+1)).get j) q : ℝ) at hp
  have hqpos : 0 < entry ((rays (n+1)).get j) q := by exact_mod_cast hp
  have hd := contained_bit hset ((mask_bit _ _ q).mpr ⟨hq,hqpos⟩)
  rw [Nat.testBit_or,Bool.or_eq_true] at hd
  rcases hd with hpos | hneg
  · obtain ⟨hqm,hqp⟩ := (mask_bit _ _ q).mp hpos
    exact ⟨hqm,Or.inl (show (0 : ℝ) < (entry u q : ℝ) from by exact_mod_cast hqp)⟩
  · obtain ⟨hqm,hqp⟩ := (mask_bit _ _ q).mp hneg
    exact ⟨hqm,Or.inr (show (0 : ℝ) < (entry v q : ℝ) from by exact_mod_cast hqp)⟩

private theorem survivor (n : ℕ) (i : Fin (rays n).length) (hp : 0 ≤ eval (cutAt n) (family n i)) :
    ∃ j : Fin (rays (n+1)).length, family (n+1) j = family n i := by
  let r := (rays n).get i
  change (0 : ℝ) ≤ (entry r (cutAt n) : ℝ) at hp
  have he : 0 ≤ entry r (cutAt n) := by exact_mod_cast hp
  have hm : r ∈ rays (n+1) := List.mem_append.mpr (Or.inl
    (List.mem_filter.mpr ⟨List.get_mem _ i,decide_eq_true he⟩))
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hm
  exact ⟨j,congrArg real hj⟩

/-- One checked stage replaces the previous generating family on the new halfspace. -/
theorem cut_sound (n : ℕ) (hBefore : checkStage n = true) (hAfter : checkStage (n+1) = true)
    (hCross : checkCross n = true)
    (hspan : ∀ x ∈ K, Feasible eval (active n) x → x ∈ Submodule.span ℝ≥0 (Set.range (family n)))
    {x : Space} (hx : x ∈ K) (hn : Feasible eval (active (n+1)) x) :
    x ∈ Submodule.span ℝ≥0 (Set.range (family (n+1))) := by
  refine cut_by_support eval (active n) (cutAt n) K (family n) (family (n+1))
    (fun i => (stage_valid n hBefore i).2.1) hspan (fun j => ?_) (fun i hi => ?_) (fun a b ha hb => ?_) hx hn
  · exact ⟨(stage_valid (n+1) hAfter j).1,(stage_valid (n+1) hAfter j).2.1⟩
  · obtain ⟨j,he⟩ := survivor n i hi
    exact ⟨j,(stage_valid (n+1) hAfter j).2.2,fun q _ h => he ▸ h⟩
  · obtain ⟨j,h⟩ := cross_cover n hCross a b ha hb
    exact ⟨j,(stage_valid (n+1) hAfter j).2.2,h⟩

end OMA.MDO4.CompactContactConeCertificate
