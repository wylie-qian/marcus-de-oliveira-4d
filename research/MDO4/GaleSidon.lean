import MDO4.GalePackedHomogeneous
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-! A short Sidon encoding for homogeneous quadratic identities. -/
namespace OMA.MDO4.GalePackedHomogeneous

/-- Each two-element multiset of indices has a distinct sum of these weights. -/
def quadraticWeight (i : Fin 35) : ℕ := 74*i.val+i.val^2%37

private instance : Fact (Nat.Prime 37) := ⟨by decide⟩

private theorem cast_remainder (n : ℕ) : ((n%37 : ℕ) : ZMod 37) = (n : ZMod 37) := by
  rw [← ZMod.val_natCast 37 n, ZMod.natCast_zmod_val]

private theorem cast_injective (i j : Fin 35)
    (h : (i.val : ZMod 37) = (j.val : ZMod 37)) : i=j := by
  have hi : i.val < 37 := i.isLt.trans (by decide)
  have hj : j.val < 37 := j.isLt.trans (by decide)
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] using congrArg ZMod.val h

theorem quadraticWeight_separates : Separates quadraticWeight 2 := by
  intro p q hp hq h
  obtain ⟨i,j,rfl⟩ := List.length_eq_two.mp hp
  obtain ⟨k,l,rfl⟩ := List.length_eq_two.mp hq
  simp only [wordIndex, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, quadraticWeight] at h
  have hsum : i.val+j.val = k.val+l.val := by
    have ha := Nat.mod_lt (i.val^2) (show 0 < 37 by decide)
    have hb := Nat.mod_lt (j.val^2) (show 0 < 37 by decide)
    have hc := Nat.mod_lt (k.val^2) (show 0 < 37 by decide)
    have hd := Nat.mod_lt (l.val^2) (show 0 < 37 by decide)
    omega
  have hres : i.val^2%37+j.val^2%37 = k.val^2%37+l.val^2%37 := by omega
  have hs : (i.val : ZMod 37)+(j.val : ZMod 37) =
      (k.val : ZMod 37)+(l.val : ZMod 37) := by
    simpa only [Nat.cast_add] using congrArg (fun a : ℕ => (a : ZMod 37)) hsum
  have hs₂ : (i.val : ZMod 37)^2+(j.val : ZMod 37)^2 =
      (k.val : ZMod 37)^2+(l.val : ZMod 37)^2 := by
    simpa only [Nat.cast_add, cast_remainder, Nat.cast_pow] using
      congrArg (fun a : ℕ => (a : ZMod 37)) hres
  have h₂ : 2*((i.val : ZMod 37)*(j.val : ZMod 37) -
      (k.val : ZMod 37)*(l.val : ZMod 37)) = 0 := by
    linear_combination ((i.val : ZMod 37)+(j.val : ZMod 37)+
      (k.val : ZMod 37)+(l.val : ZMod 37))*hs-hs₂
  have hprod := sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left (by decide : (2 : ZMod 37) ≠ 0))
  have hroot : ((i.val : ZMod 37)-(k.val : ZMod 37))*
      ((i.val : ZMod 37)-(l.val : ZMod 37)) = 0 := by
    linear_combination (i.val : ZMod 37)*hs-hprod
  rcases mul_eq_zero.mp hroot with hk | hl
  · have hik := cast_injective i k (sub_eq_zero.mp hk)
    have hjl : j=l := Fin.ext (by simpa only [hik, Nat.add_left_cancel_iff] using hsum)
    rw [hik, hjl]
  · have hil := cast_injective i l (sub_eq_zero.mp hl)
    have hjk : j=k := Fin.ext (by simpa only [hil, Nat.add_comm l.val j.val,
      Nat.add_right_cancel_iff] using hsum)
    rw [hil, hjk]
    exact List.Perm.swap _ _ _

end OMA.MDO4.GalePackedHomogeneous
