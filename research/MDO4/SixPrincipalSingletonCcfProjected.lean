import MDO4.SixPrincipalSingletonCcfInterpolation

/-! Six integer coefficient tests per crossed coefficient in the high-product region. -/
namespace OMA.MDO4.SixPrincipalSingletonCcfProjected

open SixPrincipalSingletonCcfInterpolation (chartType order slicedValue slicedValue_eq)
open SixPrincipalSingletonCcfSlices (sliceDegree increment incrementValue incrementValue_eq)
open SixPrincipalSingletonCcfData (width)
open PackedSignSlicing (Interpolates sample weightedValue)

def weights : Fin 6 → Fin 6 → ℤ :=
  ![![120,0,0,0,0,0],
    ![-274,600,-600,400,-150,24],
    ![225,-770,1070,-780,305,-50],
    ![-85,355,-590,490,-205,35],
    ![15,-70,130,-120,55,-10],
    ![-1,5,-10,10,-5,1]]

private theorem interpolates : Interpolates weights 120 := by
  unfold Interpolates
  decide +kernel

private def box (p : Fin 4) (large : Bool) (i : Fin 6) : ℕ :=
  if i = order.symm 0 then 5 else sliceDegree p (chartType large) i

/-- Metadata is checked separately from the large integer evaluations. -/
def metadata (p : Fin 4) (large k : Bool) : Bool :=
  SectionExpression.checkBounds (box p large) (width p (chartType large)) (increment p (chartType large) k)

/-- The packed sign of one exact, factorial-scaled univariate coefficient. -/
def check (p : Fin 4) (large k : Bool) (j : Fin 6) : Bool :=
  PackedSignCertificate.checkBox (box p large ∘ order.symm ∘ Fin.succ) (width p (chartType large)+7)
    (slicedValue weights j p large k)

/-- A successful row of exact sign checks controls the original crossed coefficient. -/
theorem nonneg (p : Fin 4) (large k : Bool) (hm : metadata p large k = true) (hs : ∀ j, check p large k j = true)
    (z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i) : 0 ≤ (increment p (chartType large) k).value z := by
  have hb : (120:ℤ)*(2:ℤ)^width p (chartType large) ≤ (2:ℤ)^(width p (chartType large)+7) := by
    rw [pow_add,mul_comm ((2:ℤ)^width p (chartType large)) ((2:ℤ)^7)]
    exact mul_le_mul_of_nonneg_right (by decide) (by positivity)
  refine SectionExpression.nonneg_of_interpolation_signs (box p large) (width p (chartType large)) _
    order (increment p (chartType large) k) 120 (by decide) hb
    (SectionExpression.checkNonnegativeAtWith_zero_of_bounds _ _ _ hm) weights interpolates
    (incrementValue p (chartType large) k) (incrementValue_eq p (chartType large) k) ?_ z hz
  intro j
  have h := hs j
  change PackedSignCertificate.checkBox _ _ (slicedValue weights j p large k) = true at h
  rw [funext (slicedValue_eq weights j p large k)] at h
  exact h

end OMA.MDO4.SixPrincipalSingletonCcfProjected
