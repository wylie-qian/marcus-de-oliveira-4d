import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! A rectangle of equal real matching heights forces a row or column symmetry. -/
namespace OMA.MDO4.ContactRectangleIdentity

open scoped Matrix BigOperators
open Matrix

private abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Perm := Equiv.Perm (Fin 4)

def product (A : Mat) (p : Perm) : ℂ := ∏ i, A i (p i)

/-- Four points on a vertical line with equal opposite products agree along one edge. -/
private theorem equal_edge (u v w z : ℂ) (M : ℝ) (hM : M ≠ 0)
    (hu : u.re = M) (hv : v.re = M) (hw : w.re = M) (hz : z.re = M)
    (h : u*z = v*w) : u = v ∨ u = w := by
  have him := congrArg Complex.im h
  simp only [Complex.mul_im, hu, hv, hw, hz] at him
  have hsum : u.im + z.im = v.im + w.im := by
    apply mul_left_cancel₀ hM
    linear_combination him
  have hre := congrArg Complex.re h
  simp only [Complex.mul_re, hu, hv, hw, hz] at hre
  have hprod : (u.im-v.im)*(u.im-w.im) = 0 := by
    linear_combination u.im*hsum + hre
  rcases mul_eq_zero.mp hprod with hl | hr
  · exact Or.inl (Complex.ext (hu.trans hv.symm) (sub_eq_zero.mp hl))
  · exact Or.inr (Complex.ext (hu.trans hw.symm) (sub_eq_zero.mp hr))

/-- The two complementary principal pairs of the standard rectangle. -/
theorem zero_minor_of_rectangle (A : Mat) (M : ℝ) (hM : M ≠ 0)
    (h : ∀ p ∈ ({1, Equiv.swap (0 : Fin 4) 1, Equiv.swap 2 3,
        Equiv.swap 0 1 * Equiv.swap 2 3} : Finset Perm), (product A p).re = M) :
    (A 0 0 ≠ 0 ∧ A 0 0*A 1 1 = A 0 1*A 1 0) ∨
      (A 2 2 ≠ 0 ∧ A 2 2*A 3 3 = A 2 3*A 3 2) := by
  let a := A 0 0*A 1 1
  let b := A 0 1*A 1 0
  let c := A 2 2*A 3 3
  let d := A 2 3*A 3 2
  have h₀ : product A 1 = a*c := by simp [product, a, c, Fin.prod_univ_four]; ring
  have h₁ : product A (Equiv.swap 0 1) = b*c := by
    have hp : (⇑(Equiv.swap (0 : Fin 4) 1) : Fin 4 → Fin 4) = ![1,0,2,3] := by decide +kernel
    simp [product, b, c, Fin.prod_univ_four, hp]; ring
  have h₂ : product A (Equiv.swap 2 3) = a*d := by
    have hp : (⇑(Equiv.swap (2 : Fin 4) 3) : Fin 4 → Fin 4) = ![0,1,3,2] := by decide +kernel
    simp [product, a, d, Fin.prod_univ_four, hp]; ring
  have h₃ : product A (Equiv.swap 0 1 * Equiv.swap 2 3) = b*d := by
    have hp : (⇑(Equiv.swap 0 1 * Equiv.swap 2 3 : Perm) : Fin 4 → Fin 4) = ![1,0,3,2] := by
      decide +kernel
    simp [product, b, d, Fin.prod_univ_four, hp]; ring
  have hu := (congrArg Complex.re h₀).symm.trans (h 1 (by simp))
  have hv := (congrArg Complex.re h₁).symm.trans (h (Equiv.swap 0 1) (by simp))
  have hw := (congrArg Complex.re h₂).symm.trans (h (Equiv.swap 2 3) (by simp))
  have hz := (congrArg Complex.re h₃).symm.trans (h _ (by simp))
  have hi : a*c ≠ 0 := by intro he; rw [he, Complex.zero_re] at hu; exact hM hu.symm
  have ha := (mul_ne_zero_iff.mp hi).1
  have hc := (mul_ne_zero_iff.mp hi).2
  rcases equal_edge _ _ _ _ M hM hu hv hw hz (by ring) with hleft | hright
  · exact Or.inl ⟨(mul_ne_zero_iff.mp ha).1, mul_right_cancel₀ hc hleft⟩
  · exact Or.inr ⟨(mul_ne_zero_iff.mp hc).1, mul_left_cancel₀ ha hright⟩

private theorem product_split (A : Mat) (p : Perm) (i j : Fin 4) (hij : i ≠ j) :
    product A p = A i (p i)*A j (p j)* ∏ k ∈ (Finset.univ.erase i).erase j, A k (p k) := by
  classical
  let f (k : Fin 4) := A k (p k)
  change ∏ k, f k = _
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) f (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) f (a := j) (by simp [hij.symm]), mul_assoc]

private theorem row_swap_of_pair (A : Mat) (i j : Fin 4) (hij : i ≠ j)
    (hm : ∀ a b, A i a*A j b = A i b*A j a) (p : Perm) :
    product A (p * Equiv.swap i j) = product A p := by
  rw [product_split A _ i j hij, product_split A p i j hij]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [← hm (p i) (p j)]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  have hk' := (Finset.mem_erase.mp hk).2
  rw [Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hk').1 (Finset.mem_erase.mp hk).1]

private theorem transpose_product (A : Mat) (p : Perm) : product A.transpose p = product A p⁻¹ := by
  simpa only [product, Matrix.transpose_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] using
    Equiv.prod_comp p (fun j => A j (p⁻¹ j))

/-- A zero two-by-two minor with a nonzero pivot forces one of the two matching symmetries. -/
theorem symmetries_of_minor (A : Mat) (hA : A.rank ≤ 2) (i j a b : Fin 4)
    (hij : i ≠ j) (hab : a ≠ b) (hp : A i a ≠ 0)
    (hm : A i a*A j b = A i b*A j a) :
      (∀ p : Perm, product A (p*Equiv.swap i j) = product A p) ∨
      (∀ p : Perm, product A (Equiv.swap a b*p) = product A p) := by
  have haux (u v : Fin 4) : (A i a*A j v - A j a*A i v)*(A i a*A u b-A i b*A u a) = 0 := by
    let B := A.submatrix ![i,j,u] ![a,b,v]
    have hd : B.det = 0 := by
      by_contra hn
      have hthree : 3 ≤ B.rank := by simp [Matrix.rank_of_det_ne_zero hn]
      exact (by decide : ¬ (3 ≤ 2)) (hthree.trans ((Matrix.rank_submatrix_le _ _ _).trans hA))
    rw [Matrix.det_fin_three] at hd
    dsimp [B, Matrix.submatrix_apply] at hd
    linear_combination -A i a * hd + (A i a*A u v-A i v*A u a)*hm
  by_cases hh : ∀ v, A i a*A j v = A j a*A i v
  · exact Or.inl fun p => row_swap_of_pair A i j hij (fun x y => by
      apply mul_left_cancel₀ hp
      linear_combination A i x*hh y - A i y*hh x) p
  · push Not at hh
    obtain ⟨v,hv⟩ := hh
    have hc (u : Fin 4) : A i a*A u b = A i b*A u a :=
      sub_eq_zero.mp ((mul_eq_zero.mp (haux u v)).resolve_left (sub_ne_zero.mpr hv))
    right
    intro p
    have he := row_swap_of_pair A.transpose a b hab (fun x y => by
      simp only [Matrix.transpose_apply]
      apply mul_left_cancel₀ hp
      linear_combination A x a*hc y - A y a*hc x) p⁻¹
    rw [transpose_product, transpose_product, _root_.mul_inv_rev, inv_inv,
      Equiv.swap_inv] at he
    exact he

end OMA.MDO4.ContactRectangleIdentity
