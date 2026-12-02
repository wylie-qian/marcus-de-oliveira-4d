import MDO4.SixRow96Packed

/-! Reuse the same five packed radial coefficients in every extrapolation check. -/
namespace OMA.MDO4.SixRow96PackedReuse

open scoped BigOperators Matrix
open SectionPolynomial (Term)
open SectionExpression (Expr)
open CrossedScalePolynomial (slice degree)
open SixRow96Radial (moving terms weighted coefficients)
open SixRow96Packed (chart clearing cacheCaps lower expression fast check)
open SixRow96ChartsData (box bits)
open PackedSignCertificate (checkBox place)

private def exponents (c : LaurentSection.Chart 6 6 12) (t : Term 6) (j : Fin 12) : ℕ :=
  clearing j+(∑ i, c.numerator i j*t.powers i)-(∑ i, c.denominator i j*t.powers i)

private def factorProduct (c : Fin 5) (z : Fin 6 → ℤ) (t : Term 6) : ℤ :=
  (LaurentSection.factors (chart c) (exponents (chart c) t)).value z

private theorem cons_value (c : Fin 5) (z : Fin 6 → ℤ) (t : Term 6) (l : List (Term 6)) :
    (LaurentSection.cleared (chart c) clearing (t::l)).value z =
      t.coefficient*factorProduct c z t+(LaurentSection.cleared (chart c) clearing l).value z := by
  change (FiveChamberCertificate.constant t.coefficient : Expr 6).value z * factorProduct c z t + _ = _
  rw [FiveChamberCertificate.constant_value,Int.cast_id]

private theorem weighted_cleared (c k : Fin 5) (z : Fin 6 → ℤ) (l : List (Term 6)) :
    (LaurentSection.cleared (chart c) clearing (weighted k l)).value z =
    ∑ j : Fin 5, coefficients k j*(LaurentSection.cleared (chart c) clearing (slice moving l j.val)).value z := by
  induction l with
  | nil => simp [weighted,slice,LaurentSection.cleared]
  | cons t l ih =>
    let d := degree moving t
    let y := t.coefficient*factorProduct c z t
    have hs (j : Fin 5) : (LaurentSection.cleared (chart c) clearing (slice moving (t::l) j.val)).value z =
        (if d = j.val then y else 0)+(LaurentSection.cleared (chart c) clearing (slice moving l j.val)).value z := by
      by_cases h : d = j.val <;> simp [slice,← show d = degree moving t from rfl,h,y,cons_value]
    simp_rw [hs,mul_add,Finset.sum_add_distrib,← ih]
    have he : (∑ j : Fin 5, coefficients k j*(if d = j.val then y else 0)) = SixRow96Radial.weight k d*y := by
      by_cases hd : d < 5
      · let j₀ : Fin 5 := ⟨d,hd⟩
        rw [Finset.sum_eq_single j₀]
        · simp [SixRow96Radial.weight,hd,j₀]
        · intro j _ hj
          have hn : d ≠ j.val := fun he => hj (Fin.ext he.symm)
          simp [hn]
        · simp
      · rw [Finset.sum_eq_zero]
        · simp [SixRow96Radial.weight,hd]
        · intro j _
          have hn : d ≠ j.val := fun he => hd (he ▸ j.isLt)
          simp [hn]
    rw [he]
    simp only [weighted,List.map_cons,cons_value]
    change _ * t.coefficient * factorProduct c z t + _ = _
    simp only [d,y,mul_assoc]

private def anchor : Term 6 := ⟨-1,![0,0,1,0,0,0]⟩

private def packedPoint {n : ℕ} (d : Fin n → ℕ) (w : ℕ) (i : Fin n) : ℤ :=
  ↑((1 : ℕ) <<< ((w+1)*place d i))

private def evaluateSlice (c : Fin 5) (j : ℕ) (x : Fin 6 → ℤ) : ℤ :=
  LaurentFastValue.evaluateWithCaps (chart c) clearing (slice moving terms j) cacheCaps x

private def evaluateAnchor (c : Fin 5) (x : Fin 6 → ℤ) : ℤ :=
  LaurentFastValue.evaluateWithCaps (chart c) clearing [anchor] cacheCaps x

private def mix (k : Fin 5) (v : Fin 5 → ℤ) (vA : ℤ) : ℤ :=
  vA+coefficients k 0*v 0+coefficients k 1*v 1+coefficients k 2*v 2+coefficients k 3*v 3+coefficients k 4*v 4

private theorem mix_cleared (c k : Fin 5) (x : Fin 6 → ℤ) (l : List (Term 6)) :
    mix k (fun j => (LaurentSection.cleared (chart c) clearing (slice moving l j.val)).value x)
      ((LaurentSection.cleared (chart c) clearing [anchor]).value x) =
      (LaurentSection.cleared (chart c) clearing (anchor::weighted k l)).value x := by
  unfold mix
  rw [cons_value c _ anchor [],cons_value c _ anchor (weighted k l),weighted_cleared,Fin.sum_univ_five]
  have hn : (LaurentSection.cleared (chart c) clearing []).value x = 0 := by
    simp only [LaurentSection.cleared,FiveChamberCertificate.constant_value,Int.cast_id]
  have h0 : (0 : Fin 5).val = 0 := rfl
  have h1 : (1 : Fin 5).val = 1 := rfl
  have h2 : (2 : Fin 5).val = 2 := rfl
  have h3 : (3 : Fin 5).val = 3 := rfl
  have h4 : (4 : Fin 5).val = 4 := rfl
  simp only [hn,add_zero,h0,h1,h2,h3,h4,add_assoc]

private theorem mix_eq (c k : Fin 5) (x : Fin 6 → ℤ) :
    mix k (fun j => evaluateSlice c j.val x) (evaluateAnchor c x) = fast c k x := by
  simp only [evaluateSlice,evaluateAnchor,fast,LaurentFastValue.evaluateWithCaps_eq]
  exact mix_cleared c k x terms

private def force {α : Type*} (x : ℤ) (f : ℤ → α) : α :=
  match x with
  | .ofNat n => f (.ofNat n)
  | .negSucc n => f (.negSucc n)

@[simp] private theorem force_eq {α : Type*} (x : ℤ) (f : ℤ → α) : force x f = f x := by cases x <;> rfl

private def gather {α : Type*} (c : Fin 5) (x : Fin 6 → ℤ) (next : (Fin 5 → ℤ) → ℤ → α) : α :=
  force (evaluateSlice c 0 x) fun v0 =>
  force (evaluateSlice c 1 x) fun v1 =>
  force (evaluateSlice c 2 x) fun v2 =>
  force (evaluateSlice c 3 x) fun v3 =>
  force (evaluateSlice c 4 x) fun v4 =>
  force (evaluateAnchor c x) fun vA => next ![v0,v1,v2,v3,v4] vA

private theorem gather_eq {α : Type*} (c : Fin 5) (x : Fin 6 → ℤ) (next : (Fin 5 → ℤ) → ℤ → α) :
    gather c x next = next (fun j => evaluateSlice c j.val x) (evaluateAnchor c x) := by
  simp only [gather,force_eq]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- All five coefficient comparisons use the same six intermediate integer values. -/
def checkedSigns (c : Fin 5) : Bool :=
  gather c (packedPoint (box c) (bits c)) fun v a =>
    (List.finRange 5).all fun k => checkBox (box c) (bits c) (fun _ => mix k v a)

/-- Metadata keeps the same small syntax tests as the individual checker. -/
def checkedBounds (c : Fin 5) : Bool := (List.finRange 5).all fun k =>
  SectionExpression.checkBounds (box c) (bits c) (expression c k)

private theorem boundsAt (c k : Fin 5) (h : checkedBounds c = true) :
    SectionExpression.checkBounds (box c) (bits c) (expression c k) = true :=
  List.all_eq_true.mp h k (List.mem_finRange k)

private theorem check_const_eq {n : ℕ} (d : Fin n → ℕ) (w : ℕ) (f : (Fin n → ℤ) → ℤ)
    (v : ℤ) (h : v = f (packedPoint d w)) : checkBox d w (fun _ => v) = checkBox d w f :=
  congrArg (fun u => checkBox d w (fun _ => u)) h

private theorem accepted {n : ℕ} (d : Fin n → ℕ) (w : ℕ) (e : Expr n) (f : (Fin n → ℤ) → ℤ)
    (hb : SectionExpression.checkBounds d w e = true) (hs : checkBox d w f = true) :
    SectionExpression.checkNonnegativeAtWith d w e f = true := by
  simpa only [SectionExpression.checkBounds,SectionExpression.checkNonnegativeAtWith,hs,Bool.and_true] using hb

theorem checked (c k : Fin 5) (hb : checkedBounds c = true) (hs : checkedSigns c = true) : check c k = true := by
  let d := box c
  let w := bits c
  let x := packedPoint d w
  let next (v : Fin 5 → ℤ) (a : ℤ) := (List.finRange 5).all fun k => checkBox d w (fun _ => mix k v a)
  have hall := (gather_eq c x next).symm.trans hs
  have hOne := List.all_eq_true.mp hall k (List.mem_finRange k)
  have hh := check_const_eq d w (fast c k) _ (mix_eq c k x)
  exact accepted d w (expression c k) (fast c k) (boundsAt c k hb) (hh.symm.trans hOne)

private def perm : Equiv.Perm (Fin 6) := Equiv.swap 0 5
private def fixedBox (c : Fin 5) (i : Fin 6) : ℕ := if i = 5 then 2 else box c i
private def tailBox (c : Fin 5) : Fin 5 → ℕ := fixedBox c ∘ perm.symm ∘ Fin.succ
private def sliceBits (c : Fin 5) : ℕ := bits c+1

private theorem box_eq (c : Fin 5) : fixedBox c = box c := by
  funext i
  revert c i
  decide +kernel

private def weights : Fin 3 → Fin 3 → ℤ := ![![2,0,0],![-3,4,-1],![1,-2,1]]

private theorem interp : PackedSignSlicing.Interpolates weights 2 := by
  unfold PackedSignSlicing.Interpolates
  decide +kernel

private def point (c : Fin 5) (i : Fin 3) : Fin 6 → ℤ :=
  PackedSignSlicing.sample perm (i.val : ℤ) (packedPoint (tailBox c) (sliceBits c))

/-- Degree two in the last chart coordinate allows a smaller mask for each coefficient. -/
def checkedSlices (c : Fin 5) : Bool :=
  gather c (point c 0) fun u a =>
  gather c (point c 1) fun v b =>
  gather c (point c 2) fun w d =>
    (List.finRange 5).all fun k => (List.finRange 3).all fun j =>
      checkBox (tailBox c) (sliceBits c) (fun _ =>
        PackedSignSlicing.weightedValue weights j ![mix k u a,mix k v b,mix k w d])

theorem sliced_nonneg (c k : Fin 5) (hb : checkedBounds c = true) (hc : checkedSlices c = true)
    (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ (expression c k).value x := by
  have hsize : (2:ℤ)*(2:ℤ)^bits c ≤ (2:ℤ)^sliceBits c := by
    rw [sliceBits,pow_succ,mul_comm]
  have hmeta : SectionExpression.checkNonnegativeAtWith (fixedBox c) (bits c) (expression c k) (fun _ => 0) = true := by
    rw [box_eq]
    exact SectionExpression.checkNonnegativeAtWith_zero_of_bounds _ _ _ (boundsAt c k hb)
  have hco (j : Fin 3) : checkBox (tailBox c) (sliceBits c)
      (fun z => PackedSignSlicing.weightedValue weights j (fun t => fast c k (PackedSignSlicing.sample perm (t.val : ℤ) z))) = true := by
    simp only [checkedSlices,gather_eq] at hc
    have hK := List.all_eq_true.mp hc k (List.mem_finRange k)
    have h := List.all_eq_true.mp hK j (List.mem_finRange j)
    have hf : (![mix k (fun n => evaluateSlice c n.val (point c 0)) (evaluateAnchor c (point c 0)),
                 mix k (fun n => evaluateSlice c n.val (point c 1)) (evaluateAnchor c (point c 1)),
                 mix k (fun n => evaluateSlice c n.val (point c 2)) (evaluateAnchor c (point c 2))] : Fin 3 → ℤ) =
        fun t => fast c k (point c t) := by
      funext t
      fin_cases t
      · exact mix_eq c k (point c 0)
      · exact mix_eq c k (point c 1)
      · exact mix_eq c k (point c 2)
    let f (z : Fin 5 → ℤ) := PackedSignSlicing.weightedValue weights j
      (fun t => fast c k (PackedSignSlicing.sample perm (t.val : ℤ) z))
    have he := check_const_eq (tailBox c) (sliceBits c) f _
      (congrArg (PackedSignSlicing.weightedValue weights j) hf)
    exact he.symm.trans h
  change 0 ≤ (expression c k).value x
  exact SectionExpression.nonneg_of_interpolation_signs (fixedBox c) (bits c) (sliceBits c) perm (expression c k)
    2 (by decide) hsize hmeta weights interp (fast c k) (SixRow96Packed.fast_eq c k) hco x hx

end OMA.MDO4.SixRow96PackedReuse
