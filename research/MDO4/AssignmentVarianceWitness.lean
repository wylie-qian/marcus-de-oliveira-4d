import MDO4.RelaxedWitness

/-! The all-orders relaxed law has nonnegative variance for every real assignment cost. -/
namespace OMA.MDO4.AssignmentVarianceWitness

open scoped BigOperators
open RelaxedWitness (Perm numerator)

private abbrev Cell := Fin 4 × Fin 4

private def indicator (σ : Perm) (p : Cell) : ℤ := if σ p.1 = p.2 then 1 else 0

private def column (p : Cell) : ℤ := ∑ σ, numerator σ * indicator σ p

private def covariance (p q : Cell) : ℤ :=
  10000 * (∑ σ, numerator σ * indicator σ p * indicator σ q) - column p * column q

private def scale : ℤ := 110256415020066246757886094510696012670577681408523713325784583375186960989293900211803

private def mult : Fin 9 → ℤ := ![73947964466845235920782088873706245922587311474529653471351162558810839027024748633,7646809281449543621390941593077026938251924523194062797114499986123770559524500,898543112883960088656491331006717298964678274168471617199286762860675967498995000,859623671875055909144879311435963976503108585114654096516624476455000,19617654209169416776989890168183601633288929017824640062454500,1735507034704492158041475569035354864024596194388844235000,43053305776033509695532702783674033333947260693894250,61407098097551706721923415479553294416530006269635141556238440550,41285205518021299706970553197006720833303070731670919689130480070205589488013682420920787200]

private def factor : Fin 9 → Fin 4 → Fin 4 → ℤ := ![
  ![![29820,-24489,-1722,-3609],![-24489,18320,21891,-15722],![-1722,-19609,-1680,23011],![-3609,25778,-18489,-3680]],
  ![![0,14505651,-4685562,-9820089],![-235369,-187749,108804,314314],![-282142,-10081305,430031,9933416],![517511,-4236597,4146727,-427641]],
  ![![0,0,690522,-690522],![83460,-62958,-111930,91428],![-68086,-483211,18368,532929],![-15374,546169,-596960,66165]],
  ![![0,0,0,0],![1365272790986,-14009658957,-881456262225,-469806869804],![-438926718409,39639160665,-37845639580,437133197324],![-926346072577,-25629501708,919301901805,32673672480]],
  ![![0,0,0,0],![0,1372195852508873,-2021071780047741,648875927538868],![1843806139228530,-844195046725498,-172301660461617,-827309432041415],![-1843806139228530,-528000805783375,2193373440509358,178433504502547]],
  ![![0,0,0,0],![0,0,462979100271606426,-462979100271606426],![-362072330882761993,-50108751576633922,-48857455673206421,461038538132602336],![362072330882761993,50108751576633922,-414121644598400005,1940562139004090]],
  ![![0,0,0,0],![0,0,0,0],![55314116119444702060,-48684165981636831515,-17093710588138447024,10463760450330576479],![-55314116119444702060,48684165981636831515,17093710588138447024,-10463760450330576479]],
  ![![0,0,0,0],![0,0,0,0],![0,21986807718825,-8080371044356,-13906436674469],![0,-21986807718825,8080371044356,13906436674469]],
  ![![0,0,0,0],![0,0,0,0],![0,0,1,-1],![0,0,-1,1]]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
private theorem gram : ∀ p q : Cell, scale * covariance p q =
    ∑ k, mult k * factor k p.1 p.2 * factor k q.1 q.2 := by decide +kernel

private theorem positive : 0 < scale ∧ ∀ k, 0 < mult k := by decide +kernel

private def form {ι : Type*} [Fintype ι] (G : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, G i j * x i * x j

private theorem form_squares {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : κ → ι → ℝ) (d : κ → ℝ) (x : ι → ℝ) :
    form (fun i j => ∑ k, d k * v k i * v k j) x = ∑ k, d k * (∑ i, v k i * x i)^2 := by
  unfold form
  simp_rw [pow_two, Fintype.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => ∑ k, d k * v k i * v k j * x i * x j)]
  conv_lhs =>
    arg 2
    intro j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem form_sub {ι : Type*} [Fintype ι] (G H : ι → ι → ℝ) (x : ι → ℝ) :
    form (fun i j => G i j - H i j) x = form G x - form H x := by
  simp [form, sub_mul, Finset.sum_sub_distrib]

private theorem form_scale {ι : Type*} [Fintype ι] (d : ℝ) (G : ι → ι → ℝ) (x : ι → ℝ) :
    form (fun i j => d * G i j) x = d * form G x := by
  simp [form, mul_assoc, Finset.mul_sum]

private theorem form_one {ι : Type*} [Fintype ι] (v x : ι → ℝ) :
    form (fun i j => v i * v j) x = (∑ i, v i * x i)^2 := by
  simpa using form_squares (κ := Unit) (fun _ => v) (fun _ => (1 : ℝ)) x

private theorem gram_nonneg (x : Cell → ℝ) : 0 ≤ form (fun i j => (covariance i j : ℝ)) x := by
  have eqn (p q : Cell) : (scale : ℝ) * (covariance p q : ℝ) =
      ∑ k, (mult k : ℝ) * (factor k p.1 p.2 : ℝ) * (factor k q.1 q.2 : ℝ) := by exact_mod_cast gram p q
  have h := form_squares (fun k (p : Cell) => (factor k p.1 p.2 : ℝ)) (fun k => (mult k : ℝ)) x
  simp_rw [← eqn] at h
  rw [form_scale] at h
  have hw (k : Fin 9) : 0 ≤ (mult k : ℝ) := by exact_mod_cast (positive.2 k).le
  have hs : 0 < (scale : ℝ) := by exact_mod_cast positive.1
  exact (mul_nonneg_iff_of_pos_left hs).mp (h ▸ Finset.sum_nonneg (fun k _ => mul_nonneg (hw k) (sq_nonneg _)))

private theorem assignment (t : Fin 4 → Fin 4 → ℝ) (σ : Perm) :
    ∑ p : Cell, (indicator σ p : ℝ) * t p.1 p.2 = ∑ i, t i (σ i) := by
  simp [Fintype.sum_prod_type, indicator, ite_mul]

private theorem mean_value (t : Fin 4 → Fin 4 → ℝ) :
    ∑ p : Cell, (column p : ℝ) * t p.1 p.2 = ∑ σ, (numerator σ : ℝ) * ∑ i, t i (σ i) := by
  simp only [column, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, assignment]

private theorem covariance_value (t : Fin 4 → Fin 4 → ℝ) :
    form (fun i j => (covariance i j : ℝ)) (fun p => t p.1 p.2) =
      10000 * (∑ σ, (numerator σ : ℝ) * (∑ i, t i (σ i))^2) -
        (∑ σ, (numerator σ : ℝ) * ∑ i, t i (σ i))^2 := by
  simp only [covariance, Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_ofNat]
  rw [form_sub, form_scale, form_squares, form_one, mean_value]
  simp_rw [assignment]

theorem mean_sq_le_mean_square (t : Fin 4 → Fin 4 → ℝ) :
    (∑ σ, RelaxedWitness.weight σ * ∑ i, t i (σ i))^2 ≤
      ∑ σ, RelaxedWitness.weight σ * (∑ i, t i (σ i))^2 := by
  have h := gram_nonneg (fun p : Cell => t p.1 p.2)
  rw [covariance_value] at h
  simp only [RelaxedWitness.weight, div_mul_eq_mul_div, ← Finset.sum_div]
  linarith

end OMA.MDO4.AssignmentVarianceWitness
