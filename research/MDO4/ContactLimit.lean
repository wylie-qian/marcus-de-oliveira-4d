import MDO4.RealProducts
import MDO4.HermitianInterval

/-! Recover the common coordinate at the infinite end of a rank-six contact
fiber and turn its centered limit into a genuine real product array. -/

namespace OMA.MDO4.ContactLimit

open scoped BigOperators Topology
open Filter ProductCone SpectralBoundary
open RelaxedOrders (permutation)

private theorem enumerated : ∀ s : ProductCone.Perm, ∃ k, permutation k = s := by decide

/-- A nonpositive array with positive unitary mean has a nonzero rectangular
second difference. -/
theorem exists_nonzero_rectangle (U : unitary (Matrix (Fin 4) (Fin 4) ℂ))
    (v : ProductCone.Perm → ℝ) (hn : ∀ s, v s ≤ 0)
    (hmean : 0 < ∑ s, weight U s * v s) :
    ∃ i, SpectralBoundary.difference (fun p => v (permutation p)) i ≠ 0 := by
  by_contra! hall
  obtain ⟨a,ha⟩ := additive_of_rectangles _ hall
  have hscore (s : ProductCone.Perm) : v s = ∑ i, a i (s i) := by
    obtain ⟨k,rfl⟩ := enumerated s
    exact ha k
  have hbound := additive_support U a 0 (fun s => (hscore s).symm.le.trans (hn s))
  simp only [← hscore] at hbound
  linarith

/-- If the centered arrays of a family of rank-two matrices tend to a real
vector detected by a rectangle, the limit lifts to a real product array. -/
theorem real_limit_of_centered_products {ι : Type*} {L : Filter ι} [L.NeBot]
    (A : ι → Mat) (hA : ∀ t, (A t).rank ≤ 2) (p : ProductCone.Perm)
    (v : ProductCone.Perm → ℝ)
    (hv : ∀ s, Tendsto (fun t => products (A t) s-products (A t) p) L (𝓝 (v s : ℂ)))
    (i : Fin 14) (hi : SpectralBoundary.difference (fun q => v (permutation q)) i ≠ 0) :
    ∃ (B : Mat) (a : ℝ), B.rank ≤ 2 ∧ ∀ s, products B s = ((v s+a : ℝ) : ℂ) := by
  let s (j : Fin 4) := permutation (rectangle i j)
  let d (t : ι) (j : Fin 4) := products (A t) (s j)-products (A t) p
  let G (t : ι) := d t 0-d t 1-d t 2+d t 3
  let Q (t : ι) := d t 0*d t 3-d t 1*d t 2
  let g := v (s 0)-v (s 1)-v (s 2)+v (s 3)
  let q := v (s 0)*v (s 3)-v (s 1)*v (s 2)
  have hg : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
  have hgLim : Tendsto G L (𝓝 (g : ℂ)) := by
    simpa only [G,d,g,Complex.ofReal_sub,Complex.ofReal_add] using
      ((((hv (s 0)).sub (hv (s 1))).sub (hv (s 2))).add (hv (s 3)))
  have hqLim : Tendsto Q L (𝓝 (q : ℂ)) := by
    simpa only [Q,d,q,Complex.ofReal_mul,Complex.ofReal_sub] using
      (((hv (s 0)).mul (hv (s 3))).sub ((hv (s 1)).mul (hv (s 2))))
  have identity (t : ι) : Q t + products (A t) p * G t = 0 := by
    have hr := product_rectangle (A t) i
    change products (A t) (s 0)*products (A t) (s 3) =
      products (A t) (s 1)*products (A t) (s 2) at hr
    dsimp only [Q,G,d]
    linear_combination hr
  have center : Tendsto (fun t => products (A t) p) L (𝓝 ((-q/g : ℝ) : ℂ)) := by
    have quotient := hqLim.neg.div hgLim hg
    simp only [Complex.ofReal_div,Complex.ofReal_neg]
    apply quotient.congr'
    filter_upwards [hgLim.eventually_ne hg] with t ht
    exact (div_eq_iff ht).2 (by linear_combination -(identity t))
  have allLim : Tendsto (fun t => products (A t)) L (𝓝 (fun s => ((v s+(-q/g) : ℝ) : ℂ))) := by
    apply tendsto_pi_nhds.mpr
    intro k
    simpa only [sub_add_cancel,Complex.ofReal_add] using (hv k).add center
  have hmem := ProductCone.isClosed_products_rank_le_two.mem_of_tendsto allLim
    (Eventually.of_forall fun t => ⟨A t,hA t,rfl⟩)
  obtain ⟨B,hB,he⟩ := hmem
  exact ⟨B,-q/g,hB,fun k => congrFun he k⟩

/-- A real permutation-product array of a complex rank-at-most-two matrix
obeys the two-sided Hermitian determinant interval. -/
theorem real_product_bounds (U : unitary (Matrix (Fin 4) (Fin 4) ℂ))
    (A : Mat) (hr : A.rank ≤ 2) (hi : ∀ s, (products A s).im = 0) :
    ∃ p q, (products A p).re ≤ (∑ s, weight U s * (products A s).re) ∧
      (∑ s, weight U s * (products A s).re) ≤ (products A q).re := by
  obtain ⟨B,hB,he,hv⟩ := RealProducts.exists_real_representative A hr hi
  have h := HermitianInterval.exists_real_entry_perm_bounds B hB hv U
  change ∃ p q, (products B p).re ≤ (∑ s, weight U s * (products B s).re) ∧
    (∑ s, weight U s * (products B s).re) ≤ (products B q).re at h
  rwa [he] at h

/-- A nonpositive real limit of centered rank-two product arrays has
nonpositive mean for the original unitary. -/
theorem no_positive_centered_limit {ι : Type*} {L : Filter ι} [L.NeBot]
    (U : unitary (Matrix (Fin 4) (Fin 4) ℂ))
    (A : ι → Mat) (hA : ∀ t, (A t).rank ≤ 2) (p : ProductCone.Perm)
    (v : ProductCone.Perm → ℝ) (hn : ∀ s, v s ≤ 0)
    (hv : ∀ s, Tendsto (fun t => products (A t) s-products (A t) p) L (𝓝 (v s : ℂ))) :
    (∑ s, weight U s * v s) ≤ 0 := by
  by_contra! hp
  obtain ⟨i,hi⟩ := exists_nonzero_rectangle U v hn hp
  obtain ⟨B,a,hB,he⟩ := real_limit_of_centered_products A hA p v hv i hi
  obtain ⟨_,s,_,hs⟩ := real_product_bounds U B hB (fun k => by rw [he]; exact Complex.ofReal_im _)
  have hmass : ∑ k, weight U k = 1 :=
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U
  simp only [he,Complex.ofReal_re,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hmass,one_mul] at hs
  linarith only [hs,hn s,hp]

end OMA.MDO4.ContactLimit
