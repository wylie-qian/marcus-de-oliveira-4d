import MDO4.SixPrincipalSingletonCcfSlices

/-! Group the three factors depending on the interpolation variable before integer evaluation. -/
namespace OMA.MDO4.SixPrincipalSingletonCcfInterpolation

open scoped BigOperators
open SectionPolynomial (Term)
open SectionExpression (Expr)
open SixPrincipalSingletonCcfData (chart chartOf principal clearing width singleton_degree_le_three)
open SixPrincipalSingletonCcfSlices (flat exponent group increment incrementValue incrementValue_eq sliceDegree)
open LaurentSection (cleared)
open FiveChamberCertificate (constant)
open PackedSignSlicing (sample weightedValue weightedValue_eq)

set_option maxRecDepth 18000
set_option maxHeartbeats 0

local instance : Add (Expr 6) := ⟨Expr.add⟩
local instance : Mul (Expr 6) := ⟨Expr.mul⟩

@[simp] private theorem add_value {R : Type*} [CommRing R] (a b : Expr 6) (z : Fin 6 → R) :
    (a+b).value z = a.value z+b.value z := rfl

@[simp] private theorem mul_value {R : Type*} [CommRing R] (a b : Expr 6) (z : Fin 6 → R) :
    (a*b).value z = a.value z*b.value z := rfl

def chartType (large : Bool) : Fin 3 := if large then 2 else 1

def order : Equiv.Perm (Fin 6) := Equiv.swap 0 3

private def indices (large : Bool) (i : Fin 3) : Fin 14 :=
  if i = 0 then (if large then 6 else 7) else if i = 1 then 8 else (if large then 11 else 12)

private theorem indices_injective (large : Bool) : Function.Injective (indices large) := by
  cases large <;> decide +kernel

private def static (p : Fin 4) (large : Bool) : LaurentSection.Chart 6 6 14 :=
  { flat p (chartType large) with
    factor := fun k => if k = indices large 0 ∨ k = indices large 1 ∨ k = indices large 2 then constant 1
      else (flat p (chartType large)).factor k }

private def dynamic {R : Type*} [CommRing R] (p : Fin 4) (large : Bool) (d f : ℕ) (z : Fin 6 → R) : R :=
  let c := flat p (chartType large)
  let i := indices large
  let a := if large then d else 2-f
  let b := if large then 2-f else d
  (c.factor (i 0)).value z^a*((c.factor (i 1)).value z^b*(c.factor (i 2)).value z^f)

private def scalarProduct {R : Type*} [CommRing R] (c : LaurentSection.Chart 6 6 14)
    (z : Fin 6 → R) (e : Fin 14 → ℕ) : R :=
  ∏ j, (c.factor j).value z^e j

private theorem cleared_cons {R : Type*} [CommRing R] (c : LaurentSection.Chart 6 6 14) (D : Fin 14 → ℕ)
    (t : Term 6) (l : List (Term 6)) (z : Fin 6 → R) :
    (cleared c D (t::l)).value z = (t.coefficient : R)*scalarProduct c z (exponent c D t)+(cleared c D l).value z := by
  change (constant t.coefficient : Expr 6).value z*(LaurentSection.factors c (exponent c D t)).value z+_ = _
  rw [FiveChamberCertificate.constant_value,LaurentFastValue.factors_value_at]
  rfl

private theorem sum_six (g : Fin 6 → ℕ) : (∑ i, g i) = g 0+(g 1+g 2+g 3+g 4+g 5) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_five]
  rfl

private theorem vector_six {T : Type*} (a b c d e f : T) :
    let v : Fin 6 → T := ![a,b,c,d,e,f]
    v 0 = a ∧ v 1 = b ∧ v 2 = c ∧ v 3 = d ∧ v 4 = e ∧ v 5 = f :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem factor_exponents (p : Fin 4) (large : Bool) (t : Term 6) :
    let e := exponent (flat p (chartType large)) (clearing (chartType large)) t
    e (indices large 0) = (if large then t.powers 3 else 2-t.powers 5) ∧
      e (indices large 1) = (if large then 2-t.powers 5 else t.powers 3) ∧ e (indices large 2) = t.powers 5 := by
  cases large <;> norm_num [indices,chartType,flat,exponent,chart,chartOf,clearing,sum_six,vector_six,List.count_cons,Fin.ext_iff]
  all_goals exact ⟨rfl,rfl,rfl⟩

private def remaining (large : Bool) : Finset (Fin 14) :=
  ((Finset.univ.erase (indices large 0)).erase (indices large 1)).erase (indices large 2)

private theorem extract {R : Type*} [CommRing R] (large : Bool) (g : Fin 14 → R) :
    (∏ j, g j) = g (indices large 0)*(g (indices large 1)*(g (indices large 2)*∏ j ∈ remaining large, g j)) := by
  have hne {i j : Fin 3} (h : i ≠ j) : indices large i ≠ indices large j := (indices_injective large).ne h
  have h₁ : indices large 1 ∈ (Finset.univ.erase (indices large 0)) :=
    Finset.mem_erase.mpr ⟨hne (by decide),Finset.mem_univ _⟩
  have h₂ : indices large 2 ∈ ((Finset.univ.erase (indices large 0)).erase (indices large 1)) :=
    Finset.mem_erase.mpr ⟨hne (by decide),Finset.mem_erase.mpr ⟨hne (by decide),Finset.mem_univ _⟩⟩
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ (indices large 0)),
    ← Finset.mul_prod_erase (Finset.univ.erase (indices large 0)) g h₁,
    ← Finset.mul_prod_erase ((Finset.univ.erase (indices large 0)).erase (indices large 1)) g h₂]
  rfl

private theorem factor_out {R : Type*} [CommRing R] (p : Fin 4) (large : Bool) (t : Term 6) (z : Fin 6 → R) :
    let l := flat p (chartType large)
    let r := static p large
    let D := clearing (chartType large)
    scalarProduct l z (exponent l D t) =
      dynamic p large (t.powers 3) (t.powers 5) z*scalarProduct r z (exponent r D t) := by
  let i := indices large
  let l := flat p (chartType large)
  let r := static p large
  let D := clearing (chartType large)
  let e := exponent l D t
  let g (j : Fin 14) := ((l.factor j).value z)^e j
  let h (j : Fin 14) := ((r.factor j).value z)^e j
  change (∏ j, g j) = dynamic p large (t.powers 3) (t.powers 5) z*(∏ j, h j)
  have hi₀ : h (i 0) = 1 := by simp [h,r,static,i,FiveChamberCertificate.constant_value]
  have hi₁ : h (i 1) = 1 := by simp [h,r,static,i,FiveChamberCertificate.constant_value]
  have hi₂ : h (i 2) = 1 := by simp [h,r,static,i,FiveChamberCertificate.constant_value]
  have hr : (∏ j ∈ remaining large, g j) = ∏ j ∈ remaining large, h j := by
    apply Finset.prod_congr rfl
    intro j hj
    simp only [remaining,Finset.mem_erase,Finset.mem_univ,and_true] at hj
    simp [g,h,r,l,static,hj.1,hj.2.1,hj.2.2]
  obtain ⟨h₀,h₁,h₂⟩ := factor_exponents p large t
  change e (i 0) = _ at h₀
  change e (i 1) = _ at h₁
  change e (i 2) = _ at h₂
  rw [extract large g,extract large h,hi₀,hi₁,hi₂,one_mul,one_mul,one_mul,hr]
  dsimp only [g,dynamic]
  rw [h₀,h₁,h₂]
  ring

private abbrev terms := SixSectionData.terms 2

private def cut (i : Fin 6) (d : ℕ) (l : List (Term 6)) :=
  l.filter (fun t => decide (t.powers i = d))

private theorem grouping {R : Type*} [CommRing R] (p : Fin 4) (large : Bool) (f : ℕ) (l : List (Term 6))
    (hf : ∀ t ∈ l, t.powers 5 = f) (hd : ∀ t ∈ l, t.powers 3 ≤ 3) (z : Fin 6 → R) :
    (cleared (flat p (chartType large)) (clearing (chartType large)) l).value z =
      ∑ d : Fin 4, dynamic p large d.val f z*
        (cleared (static p large) (clearing (chartType large)) (cut 3 d.val l)).value z := by
  induction l with
  | nil => simp [cut,cleared,FiveChamberCertificate.constant_value]
  | cons t l ih =>
    let b : Fin 4 := ⟨t.powers 3,Nat.lt_succ_of_le (hd t List.mem_cons_self)⟩
    let S := static p large
    let D := clearing (chartType large)
    let T := (t.coefficient : R)*scalarProduct S z (exponent S D t)
    have hg (d : Fin 4) :
        (cleared S D (cut 3 d.val (t::l))).value z =
          (if d = b then T else 0)+(cleared S D (cut 3 d.val l)).value z := by
      by_cases h : d = b
      · subst d
        have hd' : t.powers 3 = b.val := rfl
        simp [cut,hd',cleared_cons,T]
      · have hd' : ¬t.powers 3 = d.val := fun u => h (Fin.ext u.symm)
        simp [cut,hd',h]
    dsimp only [S,D] at hg
    rw [cleared_cons,ih (fun u hu => hf u (List.mem_cons_of_mem _ hu)) (fun u hu => hd u (List.mem_cons_of_mem _ hu))]
    rw [factor_out, hf t List.mem_cons_self]
    simp only [hg,mul_add,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single b]
    · simp only [T,b,S,D,if_true]
      ring
    · intro d _ hb
      simp [hb]
    · simp

private def staticGroup (p : Fin 4) (large : Bool) (f d : ℕ) : Expr 6 :=
  cleared (static p large) (clearing (chartType large)) (cut 3 d (cut 5 f terms))

private theorem group_eq_sum {R : Type*} [CommRing R] (p : Fin 4) (large : Bool) (f : ℕ) (z : Fin 6 → R) :
    (group p (chartType large) terms f).value z =
      ∑ d : Fin 4, dynamic p large d.val f z*(staticGroup p large f d.val).value z := by
  exact grouping p large f (cut 5 f terms)
    (fun t ht => of_decide_eq_true (List.mem_filter.mp ht).2)
    (fun t ht => singleton_degree_le_three t (List.mem_filter.mp ht).1) z

private theorem principal_update {R : Type*} [CommRing R] (p : Fin 4) (z : Fin 6 → R) (r : R) :
    let P := principal p
    let w := Function.update z 3 r
    P.first.value w = P.first.value z ∧ P.second.value w = P.second.value z ∧
      P.third.value w = P.third.value z ∧ P.denominator.value w = P.denominator.value z ∧
      P.slack.value w = P.slack.value z := by
  fin_cases p <;> norm_num [principal,Fin.ext_iff]

private theorem fixed_factor {R : Type*} [CommRing R] (p : Fin 4) (large : Bool) (z : Fin 6 → R) (r : R) (i : Fin 14) :
    ((static p large).factor i).value (Function.update z 3 r) = ((static p large).factor i).value z := by
  obtain ⟨ha,hb,hc,hd,hu⟩ := principal_update p z r
  cases large <;> fin_cases i <;> norm_num [static,indices,chartType,flat,chart,chartOf,ha,hb,hc,hd,hu,Fin.ext_iff]

private theorem static_update (p : Fin 4) (large : Bool) (f d : ℕ) (z : Fin 6 → ℤ) (r : ℤ) :
    (staticGroup p large f d).value (Function.update z 3 r) = (staticGroup p large f d).value z := by
  unfold staticGroup
  induction cut 3 d (cut 5 f terms) with
  | nil => simp [cleared]
  | cons t l ih => simp only [cleared_cons, scalarProduct, fixed_factor, ih]

private theorem sample_update (t : ℤ) (z : Fin 5 → ℤ) : sample order t z = Function.update (sample order 0 z) 3 t := by
  funext i
  fin_cases i <;> rfl

private def cacheLimits (large : Bool) (f : Fin 3) : Fin 14 → ℕ :=
  if large then
    ![![14,2,2,2,6,3,0,0,0,0,0,0,0,0],![12,2,2,2,7,3,0,0,0,0,0,0,1,0],![10,2,2,2,6,2,0,0,0,0,0,0,2,0]] f
  else
    ![![14,2,2,2,6,3,7,0,0,0,0,4,0,0],![11,2,2,2,7,3,6,0,0,0,0,3,0,1],![8,2,2,2,6,2,4,0,0,0,0,2,0,2]] f

private def staticValue (p : Fin 4) (large : Bool) (f : Fin 3) (d : Fin 4) (z : Fin 6 → ℤ) : ℤ :=
  LaurentFastValue.evaluateWithCaps (static p large) (clearing (chartType large))
    (cut 3 d.val (cut 5 f.val terms)) (cacheLimits large f) z

private theorem staticValue_eq (p : Fin 4) (large : Bool) (f : Fin 3) (d : Fin 4) (z : Fin 6 → ℤ) :
    staticValue p large f d z = (staticGroup p large f.val d.val).value z :=
  LaurentFastValue.evaluateWithCaps_eq _ _ _ _ z

private def mulUnlessZero (a b : ℤ) : ℤ := if a = 0 then 0 else a*b

private theorem mulUnlessZero_eq (a b : ℤ) : mulUnlessZero a b = a*b := by
  by_cases h : a = 0 <;> simp [mulUnlessZero,h]

private def sliceGroupValue {n : ℕ} (W : Fin (n+1) → Fin (n+1) → ℤ) (j : Fin (n+1))
    (p : Fin 4) (large : Bool) (f : Fin 3) (z : Fin 5 → ℤ) : ℤ :=
  weightedValue (fun _ _ => 1) (0 : Fin (3+1)) fun d =>
    mulUnlessZero (weightedValue W j (fun t => dynamic p large d.val f.val (sample order (t.val : ℤ) z)))
      (staticValue p large f d (sample order 0 z))

private theorem sliceGroupValue_eq {n : ℕ} (W : Fin (n+1) → Fin (n+1) → ℤ) (j : Fin (n+1))
    (p : Fin 4) (large : Bool) (f : Fin 3) (z : Fin 5 → ℤ) :
    sliceGroupValue W j p large f z =
      weightedValue W j (fun t => (group p (chartType large) terms f.val).value (sample order (t.val : ℤ) z)) := by
  simp only [sliceGroupValue,weightedValue_eq,one_mul,mulUnlessZero_eq,staticValue_eq,group_eq_sum]
  have hs (t : Fin (n+1)) (d : Fin 4) :
      (staticGroup p large f.val d.val).value (sample order (t.val : ℤ) z) =
        (staticGroup p large f.val d.val).value (sample order 0 z) := by
    rw [sample_update,static_update]
  simp_rw [hs,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun d _ => (mul_assoc _ _ _)

/-- Cached interpolation with the main term sum shared across all integer nodes. -/
def slicedValue {n : ℕ} (W : Fin (n+1) → Fin (n+1) → ℤ) (j : Fin (n+1))
    (p : Fin 4) (large k : Bool) (z : Fin 5 → ℤ) : ℤ :=
  let A := sliceGroupValue W j p large 0 z
  let B := sliceGroupValue W j p large 1 z
  if k then A+B+sliceGroupValue W j p large 2 z else 2*A+B

theorem slicedValue_eq {n : ℕ} (W : Fin (n+1) → Fin (n+1) → ℤ) (j : Fin (n+1))
    (p : Fin 4) (large k : Bool) (z : Fin 5 → ℤ) :
    slicedValue W j p large k z =
      weightedValue W j (fun t => incrementValue p (chartType large) k (sample order (t.val : ℤ) z)) := by
  have ht : chartType large ≠ 0 := by cases large <;> decide
  cases k <;> simp only [slicedValue,Bool.false_eq_true,if_false,if_true,sliceGroupValue_eq,
    incrementValue_eq,increment,if_neg ht,Expr.value,FiveChamberCertificate.scale_value,Int.cast_ofNat,weightedValue_eq]
  · simp_rw [mul_add,mul_left_comm _ (2:ℤ),Finset.sum_add_distrib,← Finset.mul_sum]
    rfl
  · simp_rw [mul_add,Finset.sum_add_distrib]
    rfl

end OMA.MDO4.SixPrincipalSingletonCcfInterpolation
