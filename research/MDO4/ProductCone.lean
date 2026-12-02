import MDO4.SpectralBoundary
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Bounded representatives of permutation-product arrays in the rank-six
escape argument. An optimal diagonal matching controls every directed cycle. -/

namespace OMA.MDO4.ProductCone

open scoped BigOperators
open Matrix
open RelaxedOrders (permutation)

abbrev Label := Fin 4
abbrev Perm := Equiv.Perm Label
private abbrev Edge := Label × Label

/-- Simple directed paths ending at the given vertex, including the empty path. -/
private def path : Label → Fin 16 → List Edge :=
  ![![[], [(1,0)], [(2,0)], [(3,0)], [(1,2),(2,0)], [(1,3),(3,0)], [(2,1),(1,0)], [(2,3),(3,0)], [(3,1),(1,0)], [(3,2),(2,0)], [(1,2),(2,3),(3,0)], [(1,3),(3,2),(2,0)], [(2,1),(1,3),(3,0)], [(2,3),(3,1),(1,0)], [(3,1),(1,2),(2,0)], [(3,2),(2,1),(1,0)]],
    ![[], [(0,1)], [(2,1)], [(3,1)], [(0,2),(2,1)], [(0,3),(3,1)], [(2,0),(0,1)], [(2,3),(3,1)], [(3,0),(0,1)], [(3,2),(2,1)], [(0,2),(2,3),(3,1)], [(0,3),(3,2),(2,1)], [(2,0),(0,3),(3,1)], [(2,3),(3,0),(0,1)], [(3,0),(0,2),(2,1)], [(3,2),(2,0),(0,1)]],
    ![[], [(0,2)], [(1,2)], [(3,2)], [(0,1),(1,2)], [(0,3),(3,2)], [(1,0),(0,2)], [(1,3),(3,2)], [(3,0),(0,2)], [(3,1),(1,2)], [(0,1),(1,3),(3,2)], [(0,3),(3,1),(1,2)], [(1,0),(0,3),(3,2)], [(1,3),(3,0),(0,2)], [(3,0),(0,1),(1,2)], [(3,1),(1,0),(0,2)]],
    ![[], [(0,3)], [(1,3)], [(2,3)], [(0,1),(1,3)], [(0,2),(2,3)], [(1,0),(0,3)], [(1,2),(2,3)], [(2,0),(0,3)], [(2,1),(1,3)], [(0,1),(1,2),(2,3)], [(0,2),(2,1),(1,3)], [(1,0),(0,2),(2,3)], [(1,2),(2,0),(0,3)], [(2,0),(0,1),(1,3)], [(2,1),(1,0),(0,3)]]]

/-- Extending a path adds a vertex or erases its final simple cycle.
The second index is the permutation given by that cycle and fixed points. -/
private def step : Label → Label → Fin 16 → Fin 16 × Fin 24 :=
  ![![![(0,0), (1,0), (2,0), (3,0), (4,0), (5,0), (6,0), (7,0), (8,0), (9,0), (10,0), (11,0), (12,0), (13,0), (14,0), (15,0)], ![(1,0), (0,6), (6,0), (8,0), (0,8), (0,11), (2,6), (13,0), (3,6), (15,0), (0,9), (0,10), (2,11), (7,6), (3,8), (9,6)], ![(1,0), (6,0), (0,14), (8,0), (2,14), (13,0), (0,12), (0,15), (15,0), (3,14), (2,15), (7,14), (0,17), (0,13), (9,14), (3,12)], ![(1,0), (6,0), (8,0), (0,21), (13,0), (2,21), (15,0), (3,21), (0,19), (0,20), (7,21), (2,20), (9,21), (3,19), (0,22), (0,18)]],
    ![![(1,0), (0,6), (6,0), (8,0), (0,12), (0,19), (2,6), (13,0), (3,6), (15,0), (0,13), (0,18), (2,19), (7,6), (3,12), (9,6)], ![(0,0), (1,0), (2,0), (3,0), (4,0), (5,0), (6,0), (7,0), (8,0), (9,0), (10,0), (11,0), (12,0), (13,0), (14,0), (15,0)], ![(2,0), (4,0), (0,2), (9,0), (1,2), (11,0), (0,8), (0,3), (14,0), (3,2), (1,3), (5,2), (0,22), (0,9), (8,2), (3,8)], ![(2,0), (4,0), (9,0), (0,5), (11,0), (1,5), (14,0), (3,5), (0,11), (0,4), (5,5), (1,4), (8,5), (3,11), (0,17), (0,10)]],
    ![![(2,0), (0,14), (4,0), (9,0), (0,8), (0,20), (1,14), (11,0), (3,14), (14,0), (0,10), (0,22), (1,20), (5,14), (3,8), (8,14)], ![(2,0), (4,0), (0,2), (9,0), (1,2), (11,0), (0,12), (0,4), (14,0), (3,2), (1,4), (5,2), (0,18), (0,17), (8,2), (3,12)], ![(0,0), (1,0), (2,0), (3,0), (4,0), (5,0), (6,0), (7,0), (8,0), (9,0), (10,0), (11,0), (12,0), (13,0), (14,0), (15,0)], ![(3,0), (5,0), (7,0), (0,1), (10,0), (1,1), (12,0), (2,1), (0,15), (0,3), (4,1), (1,3), (6,1), (2,15), (0,9), (0,13)]],
    ![![(3,0), (0,21), (5,0), (7,0), (0,11), (0,15), (1,21), (10,0), (2,21), (12,0), (0,9), (0,17), (1,15), (4,21), (2,11), (6,21)], ![(3,0), (5,0), (0,5), (7,0), (1,5), (10,0), (0,19), (0,3), (12,0), (2,5), (1,3), (4,5), (0,13), (0,22), (6,5), (2,19)], ![(3,0), (5,0), (7,0), (0,1), (10,0), (1,1), (12,0), (2,1), (0,20), (0,4), (4,1), (1,4), (6,1), (2,20), (0,10), (0,18)], ![(0,0), (1,0), (2,0), (3,0), (4,0), (5,0), (6,0), (7,0), (8,0), (9,0), (10,0), (11,0), (12,0), (13,0), (14,0), (15,0)]]]

private def edge (i j : Label) : List Edge := if i = j then [] else [(i,j)]

private def matching (s : Fin 24) : List Edge :=
  edge 0 (permutation s 0) ++ edge 1 (permutation s 1) ++
  edge 2 (permutation s 2) ++ edge 3 (permutation s 3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem step_edges : ∀ (i j : Label) (k : Fin 16),
    ((path i k) ++ edge i j).Perm
      ((path j (step i j k).1) ++ matching (step i j k).2) := by decide

private def mass {K : Type*} [CommMonoid K] (x : Label → Label → K) (edges : List Edge) : K :=
  (edges.map (fun ij => x ij.1 ij.2)).prod

private theorem mass_append {K : Type*} [CommMonoid K] (x : Label → Label → K) (a b : List Edge) :
    mass x (a++b) = mass x a * mass x b := by simp [mass]

private theorem mass_nonneg {x : Label → Label → ℝ} (hx : ∀ i j, 0 ≤ x i j)
    (l : List Edge) : 0 ≤ mass x l := by
  induction l with
  | nil => simp [mass]
  | cons p l ih => exact mul_nonneg (hx p.1 p.2) ih

private theorem mass_edge {K : Type*} [CommMonoid K] {x : Label → Label → K}
    (hd : ∀ i, x i i = 1) (i j : Label) :
    mass x (edge i j) = x i j := by
  by_cases h : i = j
  · subst j
    simp [edge,mass,hd]
  · simp [edge,h,mass]

private theorem mass_matching {K : Type*} [CommMonoid K] {x : Label → Label → K}
    (hd : ∀ i, x i i = 1) (s : Fin 24) :
    mass x (matching s) = ∏ i, x i (permutation s i) := by
  simp only [matching,mass_append,mass_edge hd,Fin.prod_univ_four,mul_assoc]

/-- Nonnegative edge weights with diagonal one and all matching products
at most one admit a positive diagonal scaling making every entry at most one. -/
theorem exists_scaling {x : Label → Label → ℝ} (hx : ∀ i j, 0 ≤ x i j)
    (hd : ∀ i, x i i = 1) (hm : ∀ s : Perm, (∏ i, x i (s i)) ≤ 1) :
    ∃ d : Label → ℝ, (∀ i, 0 < d i) ∧ ∀ i j, d i * x i j ≤ d j := by
  classical
  let d (j : Label) := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 16 => mass x (path j k))
  refine ⟨d,?_,?_⟩
  · intro i
    have h := Finset.le_sup' (fun k : Fin 16 => mass x (path i k)) (Finset.mem_univ 0)
    have zero : path i 0 = [] := by fin_cases i <;> rfl
    change mass x (path i 0) ≤ d i at h
    rw [zero] at h
    exact zero_lt_one.trans_le h
  · intro i j
    obtain ⟨k,_,hmax⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
      Finset.univ_nonempty (fun k : Fin 16 => mass x (path i k))
    let v := step i j k
    have permuted := ((step_edges i j k).map (fun p : Edge => x p.1 p.2)).prod_eq
    change mass x (path i k ++ edge i j) = mass x (path j v.1 ++ matching v.2) at permuted
    rw [mass_append,mass_append,mass_edge hd,mass_matching hd] at permuted
    calc
      d i * x i j = mass x (path i k) * x i j := by rw [show d i = _ from hmax]
      _ = mass x (path j v.1) * ∏ l, x l (permutation v.2 l) := permuted
      _ ≤ mass x (path j v.1) := mul_le_of_le_one_right (mass_nonneg hx _) (hm _)
      _ ≤ d j := Finset.le_sup' (fun k : Fin 16 => mass x (path j k)) (Finset.mem_univ v.1)

abbrev Mat := Matrix Label Label ℂ

/-- The complex array records the product along each matching. -/
noncomputable def products (A : Mat) (s : Perm) : ℂ := ∏ i, A i (s i)

/-- Source of a simple path with the prescribed terminal vertex. -/
def pathSource (j : Label) (k : Fin 16) : Label := ((path j k).head?.map Prod.fst).getD j

/-- Product of matrix entries along a simple directed path. -/
noncomputable def pathProduct (A : Mat) (j : Label) (k : Fin 16) : ℂ :=
  mass (fun i l => A i l) (path j k)

theorem empty_path (A : Mat) (j : Label) : pathSource j 0 = j ∧ pathProduct A j 0 = 1 := by
  fin_cases j <;> exact ⟨rfl,rfl⟩

theorem pathProduct_of_same_source (A : Mat) (j : Label) (k : Fin 16)
    (h : pathSource j k = j) : pathProduct A j k = 1 := by
  have zero : ∀ i n, pathSource i n = i → n = 0 := by decide
  rw [zero j k h]
  exact (empty_path A j).2

/-- A directed edge extends the old path by a simple path and one matching,
which may be the identity. The two paths have the same source. -/
theorem extend_path_product (A : Mat) (hd : ∀ i, A i i = 1) (i j : Label) (k : Fin 16) :
    ∃ (n : Fin 16) (s : Perm), pathSource j n = pathSource i k ∧
      pathProduct A i k * A i j = pathProduct A j n * products A s := by
  have same : ∀ a b h, pathSource b (step a b h).1 = pathSource a h := by decide
  refine ⟨(step i j k).1,permutation (step i j k).2,same i j k,?_⟩
  have heq := ((step_edges i j k).map (fun p : Edge => A p.1 p.2)).prod_eq
  let x (a b : Label) := A a b
  change mass x (path i k ++ edge i j) = mass x (path j (step i j k).1 ++ matching (step i j k).2) at heq
  rw [mass_append x,mass_append x,mass_edge (x := x) hd,mass_matching (x := x) hd] at heq
  exact heq

private theorem products_left (r : Label → ℂ) (A : Mat) (s : Perm) :
    products (diagonal r * A) s = (∏ i, r i) * products A s := by
  simp [products,diagonal_mul,Finset.prod_mul_distrib]

private theorem products_right (r : Label → ℂ) (A : Mat) (s : Perm) :
    products (A * diagonal r) s = products A s * ∏ i, r i := by
  simp [products,mul_diagonal,Finset.prod_mul_distrib,Equiv.prod_comp s r]

private theorem products_columns (A : Mat) (p s : Perm) :
    products (A.submatrix (Equiv.refl Label) p) s = products A (s.trans p) := rfl

/-- A maximal nonzero matching on the diagonal yields a bounded representative
of the same complex array, with no increase in matrix rank. -/
theorem bounded_of_diagonal_max {A : Mat} {R : ℝ} (hR : 1 ≤ R)
    (h0 : products A 1 ≠ 0) (hbig : ‖products A 1‖ ≤ R)
    (hmax : ∀ s, ‖products A s‖ ≤ ‖products A 1‖) :
    ∃ B : Mat, B.rank ≤ A.rank ∧ products B = products A ∧ ∀ i j, ‖B i j‖ ≤ R := by
  classical
  let p (i : Label) := A i i
  have hp : (∏ i, p i) ≠ 0 := h0
  have hp' (i : Label) : p i ≠ 0 := (Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i)
  let C : Mat := diagonal (fun i => (p i)⁻¹) * A
  have hc (s : Perm) : products C s = (∏ i, p i)⁻¹ * products A s := by
    dsimp only [C]
    rw [products_left,Finset.prod_inv_distrib]
  have hdiag (i : Label) : ‖C i i‖ = 1 := by
    rw [show C i i = (p i)⁻¹ * p i from diagonal_mul ..,inv_mul_cancel₀ (hp' i),norm_one]
  have hmatch (s : Perm) : (∏ i, ‖C i (s i)‖) ≤ 1 := by
    rw [← norm_prod,← products,hc,norm_mul,norm_inv,← div_eq_inv_mul]
    exact (div_le_one (norm_pos_iff.mpr hp)).2 (hmax s)
  obtain ⟨d,hd,hscale⟩ := exists_scaling (fun i j => norm_nonneg (C i j)) hdiag hmatch
  let q (i : Label) : ℂ := d i
  have hq (i : Label) : q i ≠ 0 := Complex.ofReal_ne_zero.mpr (hd i).ne'
  have hqprod : (∏ i, q i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hq i)
  let D : Mat := (diagonal q * C) * diagonal (fun i => (q i)⁻¹)
  have hD (s : Perm) : products D s = products C s := by
    dsimp only [D]
    rw [products_right,products_left,Finset.prod_inv_distrib]
    field_simp
  have hDnorm (i j : Label) : ‖D i j‖ ≤ 1 := by
    simp only [D,mul_diagonal,diagonal_mul,norm_mul,norm_inv,q,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (hd i),abs_of_pos (hd j)]
    rw [← div_eq_mul_inv,div_le_one (hd j)]
    exact hscale i j
  let r (i : Label) : ℂ := if i = 0 then ∏ k, p k else 1
  have hr : ∏ i, r i = ∏ k, p k := by simp [r]
  refine ⟨diagonal r * D,?_,?_,?_⟩
  · exact (rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans
      ((rank_mul_le_right _ _).trans (rank_mul_le_right _ _)))
  · funext s
    rw [products_left,hr,hD,hc,← mul_assoc,mul_inv_cancel₀ hp,one_mul]
  · intro i j
    rw [diagonal_mul,norm_mul]
    by_cases hi : i = 0
    · simpa [r,hi] using (mul_le_of_le_one_right (norm_nonneg (∏ k, p k)) (hDnorm i j)).trans hbig
    · simpa [r,hi] using (hDnorm i j).trans hR

/-- A uniform bound for the product array gives a uniform entrywise bound
on a representative with the same rank bound. -/
theorem exists_bounded_representative (A : Mat) {R : ℝ} (hR : 1 ≤ R)
    (hbound : ∀ s, ‖products A s‖ ≤ R) :
    ∃ B : Mat, B.rank ≤ A.rank ∧ products B = products A ∧ ∀ i j, ‖B i j‖ ≤ R := by
  classical
  by_cases hz : ∀ s, products A s = 0
  · refine ⟨0,by simp,?_,?_⟩
    · funext s
      rw [hz s]
      simp [products]
    · simpa using fun (_ _ : Label) => (zero_le_one.trans hR)
  obtain ⟨s,_,hs⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    Finset.univ_nonempty (fun t : Perm => ‖products A t‖)
  have high (t : Perm) : ‖products A t‖ ≤ ‖products A s‖ :=
    (Finset.le_sup' (fun t : Perm => ‖products A t‖) (Finset.mem_univ t)).trans_eq hs
  have hnon : products A s ≠ 0 := by
    intro he
    exact hz fun t => norm_le_zero_iff.mp (by simpa [he] using high t)
  let P := A.submatrix (Equiv.refl Label) s
  have hi : products P 1 = products A s := rfl
  obtain ⟨B,hr,hB,hsize⟩ := bounded_of_diagonal_max (A := P) hR (by simpa only [hi] using hnon)
    (by simpa only [hi] using hbound s)
    (fun t => by rw [hi,show products P t = _ from products_columns A s t]; exact high _)
  refine ⟨B.submatrix (Equiv.refl Label) s.symm,?_,?_,fun i j => hsize i (s.symm j)⟩
  · rw [Matrix.rank_submatrix]
    simpa only [P,Matrix.rank_submatrix] using hr
  · funext t
    rw [products_columns,hB,show products P _ = _ from products_columns A s _]
    congr 1
    ext i
    simp

/-- The rank-two locus is closed. At a higher-rank matrix a normal form
exhibits a nonzero three-by-three minor after fixed changes of basis. -/
theorem isClosed_rank_le_two : IsClosed {A : Mat | A.rank ≤ 2} := by
  classical
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro A hA
  change ¬ A.rank ≤ 2 at hA
  have hthree : 3 ≤ A.rank := by omega
  obtain ⟨V,U,e,_,_,hnormal⟩ := Matrix.exists_rank_normal_form A
  let I (i : Fin 3) : Label := e.symm (Sum.inl (Fin.castLE hthree i))
  let minor (X : Mat) := (V*X*U).submatrix I I
  have hone : minor A = 1 := by
    ext i j
    simp only [minor,hnormal,Matrix.submatrix_apply,I,Equiv.apply_symm_apply,
      Matrix.fromBlocks_apply₁₁,Matrix.one_apply,Fin.castLE_inj]
  have hc : Continuous (fun X : Mat => V*X*U) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hd : Continuous fun X => (minor X).det := (hc.matrix_submatrix I I).matrix_det
  have hne : (minor A).det ≠ 0 := by rw [hone,Matrix.det_one]; exact one_ne_zero
  have hnh := (isOpen_ne_fun hd continuous_const).mem_nhds hne
  apply Filter.mem_of_superset hnh
  intro X hX hr
  have hfull : (minor X).rank = 3 := by simpa using Matrix.rank_of_det_ne_zero hX
  have hsmall := (Matrix.rank_submatrix_le (V*X*U) I I).trans
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
  change (minor X).rank ≤ X.rank at hsmall
  change X.rank ≤ 2 at hr
  omega

/-- The cone of complex matching arrays of four-by-four matrices of rank at
most two is closed, even when a sequence of matrix representatives is unbounded. -/
theorem isClosed_products_rank_le_two :
    IsClosed (products '' {A : Mat | A.rank ≤ 2}) := by
  classical
  rw [← closure_subset_iff_isClosed]
  intro z hz
  let R := 1+∑ s, ‖z s‖
  have hR : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun s _ => norm_nonneg (z s))
  let O := {y : Perm → ℂ | ∀ s, ‖y s‖ < R}
  have hopen : IsOpen O := by
    simp only [O,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun s => isOpen_lt (continuous_apply s).norm continuous_const
  have hzo : z ∈ O := by
    intro s
    have h := Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset Perm)) => norm_nonneg (z i))
      (Finset.mem_univ s)
    dsimp [R]
    linarith
  have within := hopen.inter_closure ⟨hzo,hz⟩
  let bounded := {A : Mat | ∀ i j, ‖A i j‖ ≤ R}
  have hcompact : IsCompact bounded := by
    have hball := isCompact_pi_infinite (X := fun _ : Label => ℂ)
      (fun _ : Label => isCompact_closedBall (0:ℂ) R)
    have box := isCompact_pi_infinite (X := fun _ : Label => Label → ℂ) (fun _ : Label => hball)
    have transfer := box.image (show Continuous (fun x : Label → Label → ℂ => Matrix.of x) from
      continuous_id.matrixOf)
    convert transfer using 1
    ext A
    constructor
    · intro ha
      refine ⟨A,?_,rfl⟩
      intro i j
      simpa only [Metric.mem_closedBall,dist_zero_right] using ha i j
    · rintro ⟨B,hB,rfl⟩
      intro i j
      change ‖B i j‖ ≤ R
      simpa only [Metric.mem_closedBall,dist_zero_right] using hB i j
  have hprod : Continuous products := continuous_pi fun s =>
    continuous_finsetProd _ fun i _ => continuous_id.matrix_elem i (s i)
  have hclosed := ((hcompact.inter_right isClosed_rank_le_two).image hprod).isClosed
  have zimage : z ∈ products '' (bounded ∩ {A : Mat | A.rank ≤ 2}) := by
    apply closure_minimal _ hclosed within
    rintro y ⟨hy,⟨A,hA,rfl⟩⟩
    obtain ⟨B,hr,hB,hsize⟩ := exists_bounded_representative A hR (fun s => (hy s).le)
    exact ⟨B,⟨hsize,hr.trans hA⟩,hB⟩
  obtain ⟨A,hA,rfl⟩ := zimage
  exact ⟨A,hA.2,rfl⟩

end OMA.MDO4.ProductCone
