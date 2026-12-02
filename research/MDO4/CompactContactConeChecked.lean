import MDO4.CompactContactConeCertificate

/-! Ten exact support covers and the initial matching basis certificate. -/
namespace OMA.MDO4.CompactContactConeChecked

open scoped BigOperators NNReal
open CompactContactConeCertificate (entry rays active real family eval checkStage checkCross cut_sound)
open CompactContactConeSupport (Feasible)
open BlockGapCoordinates (K interpolation interpolate_basis)
open SpectralMatching (basisIndex)

set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem stage0 : checkStage 0 = true := by decide +kernel
private theorem stage1 : checkStage 1 = true := by decide +kernel
private theorem stage2 : checkStage 2 = true := by decide +kernel
private theorem stage3 : checkStage 3 = true := by decide +kernel
private theorem stage4 : checkStage 4 = true := by decide +kernel
private theorem stage5 : checkStage 5 = true := by decide +kernel
private theorem stage6 : checkStage 6 = true := by decide +kernel
private theorem stage7 : checkStage 7 = true := by decide +kernel
private theorem stage8 : checkStage 8 = true := by decide +kernel
private theorem stage9 : checkStage 9 = true := by decide +kernel
private theorem stage10 : checkStage 10 = true := by decide +kernel

private theorem pair0 : checkCross 0 = true := by decide +kernel
private theorem pair1 : checkCross 1 = true := by decide +kernel
private theorem pair2 : checkCross 2 = true := by decide +kernel
private theorem pair3 : checkCross 3 = true := by decide +kernel
private theorem pair4 : checkCross 4 = true := by decide +kernel
private theorem pair5 : checkCross 5 = true := by decide +kernel
private theorem pair6 : checkCross 6 = true := by decide +kernel
private theorem pair7 : checkCross 7 = true := by decide +kernel
private theorem pair8 : checkCross 8 = true := by decide +kernel
private theorem pair9 : checkCross 9 = true := by decide +kernel

private theorem stages (n : Fin 11) : checkStage n.val = true := by
  fin_cases n
  · exact stage0
  · exact stage1
  · exact stage2
  · exact stage3
  · exact stage4
  · exact stage5
  · exact stage6
  · exact stage7
  · exact stage8
  · exact stage9
  · exact stage10

private theorem pairs (n : Fin 10) : checkCross n.val = true := by
  fin_cases n
  · exact pair0
  · exact pair1
  · exact pair2
  · exact pair3
  · exact pair4
  · exact pair5
  · exact pair6
  · exact pair7
  · exact pair8
  · exact pair9

private theorem initial_length : (rays 0).length = 14 := by decide +kernel

private theorem basis_value (i j : Fin 14) :
    entry ((rays 0).get (Fin.cast initial_length.symm i)) (basisIndex j) = if i = j then 1 else 0 := by
  revert i j
  decide +kernel

private theorem initial_generated (x : Fin 24 → ℝ) (hx : x ∈ K) (hn : Feasible eval (active 0) x) :
    x ∈ Submodule.span ℝ≥0 (Set.range (family 0)) := by
  classical
  obtain ⟨v,rfl⟩ := hx
  have hpositive (i : Fin 14) : 0 ≤ v i := by
    have hi := hn (basisIndex i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    change 0 ≤ SpectralCubic.interpolate v (basisIndex i) at hi
    rwa [interpolate_basis] at hi
  let I (i : Fin 14) : Fin (rays 0).length := Fin.cast initial_length.symm i
  let D := Submodule.span ℝ≥0 (Set.range (family 0))
  let r (i : Fin 14) := family 0 (I i)
  have hmem (i : Fin 14) : r i ∈ D := Submodule.subset_span (Set.mem_range_self (I i))
  have hK : (∑ i, v i • r i) ∈ K := K.sum_mem fun i _ => K.smul_mem _
    (CompactContactConeCertificate.stage_valid 0 stage0 (I i)).1
  have he : (∑ i, v i • r i) = interpolation v := by
    obtain ⟨w,hw⟩ := hK
    have hWV (j : Fin 14) : w j = v j := by
      have h := congrFun hw (basisIndex j)
      change SpectralCubic.interpolate w (basisIndex j) = _ at h
      rw [interpolate_basis] at h
      rw [h]
      have hb (i : Fin 14) : r i (basisIndex j) = if i = j then 1 else 0 := by
        change (entry ((rays 0).get (Fin.cast initial_length.symm i)) (basisIndex j) : ℝ) = _
        rw [basis_value]
        split <;> norm_num
      simp [hb,mul_ite,Finset.sum_apply]
    rw [← hw,funext hWV]
  rw [← he]
  exact D.sum_mem fun i _ => D.smul_mem (⟨v i,hpositive i⟩ : ℝ≥0) (hmem i)

private theorem generated (n : ℕ) (hn : n ≤ 10) (x : Fin 24 → ℝ) (hx : x ∈ K)
    (h : Feasible eval (active n) x) : x ∈ Submodule.span ℝ≥0 (Set.range (family n)) := by
  induction n generalizing x with
  | zero => exact initial_generated x hx h
  | succ n ih =>
      have hlt : n < 10 := hn
      exact cut_sound n (stages ⟨n,hlt.trans (by decide)⟩) (stages ⟨n+1,Nat.lt_succ_of_le hn⟩)
        (pairs ⟨n,hlt⟩) (ih (Nat.le_of_lt hlt)) hx h

private theorem active_final : active 10 = Finset.univ := by decide +kernel

/-- The last family spans the pointwise nonnegative block cone. -/
theorem final_generated (x : Fin 24 → ℝ) (hx : x ∈ K) (hn : ∀ p, 0 ≤ x p) :
    x ∈ Submodule.span ℝ≥0 (Set.range (family 10)) := by
  refine generated 10 (by decide) x hx ?_
  intro p _
  exact hn p

theorem final_valid (i : Fin (rays 10).length) (p : Fin 24) : 0 ≤ family 10 i p :=
  (CompactContactConeCertificate.stage_valid 10 stage10 i).2.1 p (active_final.symm ▸ Finset.mem_univ p)

theorem final_length : (rays 10).length = 82 := by decide +kernel

end OMA.MDO4.CompactContactConeChecked
