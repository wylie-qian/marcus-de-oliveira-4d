import MDO4.GaleWeightCounts

/-! Four short exponent projections cover homogeneous degree ten on six physical coordinates. -/
namespace OMA.MDO4.GaleSectionWeights

open scoped Matrix
open GalePackedHomogeneous
open GaleWeightCounts

/-- The first six entries are the physical coordinates. The last is the homogenizing coordinate. -/
def weights : Fin 4 → Fin 7 → ℕ := ![
  ![2421,1924,130,91,2222,600,0],
  ![761,2267,34,2485,1053,2329,0],
  ![1129,2500,2217,1057,1998,183,0],
  ![182,1441,2366,1193,870,1711,0]]

private def withMask (v : ℕ) (f : ℕ → Bool) : Bool :=
  match v with
  | 0 => f 0
  | k+1 => f (k+1)

private theorem withMask_eq (v : ℕ) (f : ℕ → Bool) : withMask v f = f v := by
  cases v <;> rfl

private def evaluateMasks (ok : (Fin 4 → ℕ) → Bool) (masks : Fin 4 → ℕ) : Bool :=
  withMask (masks 0) fun a =>
  withMask (masks 1) fun b =>
  withMask (masks 2) fun c =>
  withMask (masks 3) fun d =>
  ok ![a,b,c,d]

private theorem evaluateMasks_eq (ok : (Fin 4 → ℕ) → Bool) (masks : Fin 4 → ℕ) :
    evaluateMasks ok masks = ok masks := by
  calc
    _ = ok ![masks 0, masks 1, masks 2, masks 3] := by simp only [evaluateMasks, withMask_eq]
    _ = ok masks := congrArg ok (by funext j; fin_cases j <;> rfl)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
/-- Each of the 8,008 homogeneous monomials of degree ten has a unique exponent in at least one row. -/
theorem isolates : IsolatingFamily weights 10 := by
  apply isolates_of_counts weights 10 (fun j => repeated (weights j) 10) (fun _ => rfl)
  rw [← evaluateMasks_eq (covers weights 10) (fun j => repeated (weights j) 10)]
  decide +kernel

end OMA.MDO4.GaleSectionWeights
