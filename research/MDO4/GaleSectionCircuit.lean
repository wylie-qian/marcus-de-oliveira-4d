import MDO4.GaleCubicSum
import MDO4.GaleIndexedQuartic
import MDO4.GalePackedHomogeneous

/-! The two spectral equations as homogeneous expressions on a physical section. -/
namespace OMA.MDO4.GaleSectionCircuit

open scoped BigOperators
open GalePackedHomogeneous (Expr)
open GaleIndexedQuartic (cells termIndices termSign rectangleValues indexedQuartic)
open GaleMatchingCoordinates (extend linear)
open GaleCubicSum (matchingSign quadratic_eq_signed_matching cubic_eq_signed_matching)
open SpectralCubic (quadratic cubic ones)

variable {n d : ℕ} {R : Type*} [CommRing R]

private def total {m : ℕ} (f : Fin m → Expr n d) : Expr n d := ((List.finRange m).map f).sum

private theorem eval_total {m : ℕ} (f : Fin m → Expr n d) (x : Fin n → R) :
    (total f).eval x = ∑ i, (f i).eval x := by
  simp only [total, Expr.eval_listSum, List.map_map, Function.comp_def,
    ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

def unit (m : Fin 105) : ℤ := if (0x1b6036c06d80db0000000000000 : ℕ).testBit m then 1 else 0

private def sign (m : Fin 105) : ℤ := if m.val.testBit 0 then -1 else 1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem row_data (m : Fin 105) :
    unit m = ((List.finRange 14).map (linear m)).sum ∧ sign m = matchingSign m := by
  revert m
  decide +kernel

theorem unit_cast (m : Fin 105) : (unit m : R) = extend (ones : Fin 14 → R) m := by
  rw [(row_data m).1]
  simp [extend, ones, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

def squaredMoment (v : Fin 105 → Expr n 1) : Expr n 2 :=
  total fun m => (sign m*unit m) • ((v m).mul (v m))

def cubedMoment (v : Fin 105 → Expr n 1) : Expr n 3 :=
  total fun m => sign m • (((v m).mul (v m)).mul (v m))

def octic (v : Fin 105 → Expr n 1) : Expr n 8 :=
  let r := fun j : Fin 35 =>
    (v (cells j 1)).mul (v (cells j 2)) - (v (cells j 0)).mul (v (cells j 3))
  let atRow := fun j : Fin 48 => fun i : Fin 6 => r (termIndices j i)
  total fun j =>
    let w := atRow j
    let a := (w 0).mul (w 1)
    let b := (w 2).mul (w 3)
    let c := (w 4).mul (w 5)
    let s := a-b-c
    termSign j • (s.mul s - (4 : ℤ) • (b.mul c))

theorem eval_squaredMoment (g : Fin 14 → R) (v : Fin 105 → Expr n 1) (x : Fin n → R)
    (hv : ∀ m, (v m).eval x = extend g m) : (squaredMoment v).eval x = quadratic g := by
  rw [squaredMoment, eval_total, quadratic_eq_signed_matching]
  simp only [Expr.eval_scale, Expr.eval_mul, hv, Int.cast_mul, unit_cast, (row_data _).2, pow_two]

theorem eval_cubedMoment (g : Fin 14 → R) (v : Fin 105 → Expr n 1) (x : Fin n → R)
    (hv : ∀ m, (v m).eval x = extend g m) : (cubedMoment v).eval x = cubic g := by
  rw [cubedMoment, eval_total, cubic_eq_signed_matching]
  simp only [Expr.eval_scale, Expr.eval_mul, hv, (row_data _).2, pow_succ, pow_zero, one_mul]

theorem eval_octic (g : Fin 14 → R) (v : Fin 105 → Expr n 1) (x : Fin n → R)
    (hv : ∀ m, (v m).eval x = extend g m) : (octic v).eval x = indexedQuartic g := by
  let p := fun j : Fin 48 => fun i : Fin 6 => rectangleValues g (termIndices j i)
  change _ = ∑ j, (termSign j : R)*
    ((p j 0*p j 1-p j 2*p j 3-p j 4*p j 5)^2-4*(p j 2*p j 3)*(p j 4*p j 5))
  unfold octic
  simp only [eval_total, Expr.eval_scale, Expr.eval_mul, Expr.eval_sub, hv, Int.cast_ofNat,
    p, rectangleValues, pow_two, mul_assoc]

def shifted (v : Fin 105 → Expr n 1) (t : Expr n 1) (m : Fin 105) : Expr n 1 :=
  unit m • t - v m

theorem eval_shifted (g : Fin 14 → R) (v : Fin 105 → Expr n 1) (t : Expr n 1) (x : Fin n → R)
    (hv : ∀ m, (v m).eval x = extend g m) (m : Fin 105) :
    (shifted v t m).eval x = extend ((t.eval x) • ones - g) m := by
  simp only [shifted, Expr.eval_sub, Expr.eval_scale, hv, unit_cast, extend, ones,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_mul]

end OMA.MDO4.GaleSectionCircuit
