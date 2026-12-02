import MDO4.SharedSingletonBudget

/-! Combine the ordered principal chambers with the three reciprocal ranges of section 5. -/
namespace OMA.MDO4.SharedSingletonCoordinates

open SharedSingletonBudget (Bounds main)
open SharedPrincipal (Shape point)
open SharedReciprocal (Branch)

inductive Order
  | abc | acb | bac
  deriving DecidableEq

def index : Order → Fin 3 → Fin 3
  | .abc => ![0,1,2]
  | .acb => ![0,2,1]
  | .bac => ![1,0,2]

def sortedPoint (o : Order) (x : Fin 6 → ℝ) : Fin 3 → ℝ := x ∘ main ∘ index o

private theorem descending {x : Fin 6 → ℝ} (h : x 2 ≤ x 0) :
    ∃ o, sortedPoint o x 1 ≤ sortedPoint o x 0 ∧ sortedPoint o x 2 ≤ sortedPoint o x 1 := by
  by_cases hb : x 1 ≤ x 0
  · rcases le_total (x 2) (x 1) with hc | hc
    · exact ⟨.abc,hb,hc⟩
    · exact ⟨.acb,h,hc⟩
  · exact ⟨.bac,(lt_of_not_ge hb).le,h⟩

noncomputable def upper (x : Fin 6 → ℝ) := x 0/(1-x 0*(x 1+x 2))
noncomputable def lower (x : Fin 6 → ℝ) := x 2/(1-x 2*(x 0+x 1))

structure Parameters (o : Order) (shape : Shape) (branch : Branch) (x : Fin 6 → ℝ)
    (y z : Fin 3 → ℝ) : Prop where
  principalNonneg : ∀ i, 0 ≤ y i
  lastPositive : 0 < y 2
  reciprocalNonneg : ∀ i, 0 ≤ z i
  principal : point shape y = sortedPoint o x
  reciprocal : SharedReciprocal.Represents branch (upper x) (lower x) (1/x 3) (x 4) (x 5) z
  upperSlack : 0 < 1-x 0*(x 1+x 2)
  lowerSlack : 0 < 1-x 2*(x 0+x 1)
  above : lower x ≤ upper x

theorem parameters {x : Fin 6 → ℝ} (hx : ∀ i, 0 < x i) (h : Bounds x) (horder : x 2 ≤ x 0) :
    ∃ o shape branch y z, Parameters o shape branch x y z := by
  obtain ⟨o,h₀,h₁⟩ := descending horder
  let a := sortedPoint o x
  have ha (i : Fin 3) : 0 < a i := hx _
  have hs : a 0*(a 1+a 2)<1 := by
    cases o
    · have H := h.stars 0
      rw [show Finset.univ.erase (0 : Fin 3) = {1,2} by decide +kernel] at H
      simpa [a,sortedPoint,index,main] using H
    · have H := h.stars 0
      simpa [a,sortedPoint,index,main,Finset.sum_erase_eq_sub (Finset.mem_univ _),Fin.sum_univ_three,add_comm,add_left_comm,add_assoc] using H
    · have H := h.stars 1
      rw [show Finset.univ.erase (1 : Fin 3) = {0,2} by decide +kernel] at H
      simpa [a,sortedPoint,index,main] using H
  have sum (hm : a 0<1) : a 0+a 1+a 2 < 2 := by
    have hmid : a 1 < 1 := h₀.trans_lt hm
    have hmin : a 2 < 1 := h₁.trans_lt hmid
    have hs : ∀ i, x (main i) < 1 := by
      intro i
      cases o <;> fin_cases i <;> first | exact hm | exact hmid | exact hmin
    have H := h.small hs
    cases o <;> dsimp [a,sortedPoint,index,main] <;> linarith only [H]
  obtain ⟨shape,y,hy,hy₂,hrep⟩ := SharedPrincipal.cover (a 0) (a 1) (a 2) (ha 2) h₁ h₀ hs sum
  have hv : (![a 0,a 1,a 2] : Fin 3 → ℝ) = a := by funext i; fin_cases i <;> rfl
  rw [hv] at hrep
  obtain ⟨hu,hk⟩ := SharedReciprocal.cap_of_harmonic (hx 0) (hx 3) (hx 5) h.first
  obtain ⟨hl,hc⟩ := SharedReciprocal.cap_of_harmonic (hx 2) (hx 3) (hx 4) h.third
  have hp : x 0*x 2 < 1 := by nlinarith only [hu,mul_pos (hx 0) (hx 1)]
  have ho := SharedReciprocal.threshold_order horder hp hu hl
  obtain ⟨branch,z,hz,hr⟩ := SharedReciprocal.cover (one_div_pos.mpr (hx 3)) (hx 4) (hx 5) hk hc
  exact ⟨o,shape,branch,y,z,hy,hy₂,hz,hrep,hr,hu,hl,ho⟩

end OMA.MDO4.SharedSingletonCoordinates
