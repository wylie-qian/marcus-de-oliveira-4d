import MDO4.CompactChamberTable
import MDO4.ProjectiveSection
import MDO4.RecursiveRadixValue
import MDO4.SixChamberProjection
import MDO4.SixCrossedCosts

/-! Exact positive cone certificates after eliminating one principal cost. -/
namespace OMA.MDO4.PrincipalCrossedProjectedCone

open scoped BigOperators Matrix
open BlockGapCoordinates (ordinaryCost expectation exceptional)
open CompactChamberTable (Certificate)
open ContactOrbitData (axis)
open FiveChamberCertificate (constant coordinate sub scale constant_value coordinate_value)
open FiveChamberGenerators (dcfLabels dffLabels dcf_value crossed crossed_value)
open ProjectiveSection (Chart Represents homogeneousNumerator homogeneousNumerator_value)
open SectionExpression (Expr)
open SectionFactorBudget (PositiveOnBudget)
open SectionSupportTable (positiveCoefficients)
open SpectralOrbit (Unitary4)

variable {s n : ℕ}

private abbrev within (axes : Fin s ↪ Fin 13) (U : Unitary4) (x : Fin s → ℝ) : Prop :=
  (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional

private def chart (p q : Fin s) : Chart s where
  denominator := .add (constant 1) (.mul (coordinate p) (coordinate q))
  numerator i := if i = p then .mul (.add (constant 1) (.mul (coordinate p) (coordinate q)))
    (coordinate p) else coordinate i

private theorem normalized (axes : Fin s ↪ Fin 13) (p q : Fin s) (hpq : p ≠ q)
    (haxes : (axes p = 0 ∧ axes q = 1) ∨ (axes p = 1 ∧ axes q = 0))
    (hfree : ∀ i, i ≠ p → i ≠ q → 3 ≤ (axes i).val) (U : Unitary4)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : within axes U x) :
    ∃ z y, Represents (chart p q) x z ∧ (∀ i, 0 ≤ z i) ∧ (∀ i, 0 ≤ y i) ∧
      within axes U y ∧ ∀ i, i ≠ q → z i = y i := by
  obtain ⟨hU, hy, hbudget⟩ := SixChamberProjection.projected_budget U axes p q hpq haxes x hx hc
  let u := 1 - x p * x q
  let y := SixChamberProjection.projected axes q x u
  let z := fun i => if i = p then x i else x i / u
  have hu : 0 < u := hU
  have ha : ¬ 3 ≤ (axes p).val := by
    rcases haxes with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] <;> decide
  have hzp : z p = x p := by simp [z]
  have hzq : z q = x q/u := by simp [z, hpq.symm]
  have hden : (chart p q).denominator.value z = 1/u := by
    simp only [chart, Expr.value, coordinate_value, constant_value, Int.cast_one, hzp, hzq]
    field_simp [hu.ne']
    dsimp only [u]
    ring
  have hrep : Represents (chart p q) x z := by
    refine ⟨hden.symm ▸ one_div_pos.mpr hu, ?_⟩
    intro i
    by_cases hi : i = p
    · subst i
      simp [chart, Expr.value, hzp]
    · rw [hden]
      simp [chart, hi, z, div_eq_mul_inv, mul_comm]
  refine ⟨z, y, hrep, ?_, hy, hbudget, ?_⟩
  · intro i
    by_cases h : i = p
    · simpa only [h, hzp] using hx p
    · simpa only [z, h, if_false] using div_nonneg (hx i) hu.le
  · intro i hi
    by_cases h : i = p
    · subst i
      simp [z, y, SixChamberProjection.projected, hpq, ha]
    · simp [z, y, SixChamberProjection.projected, h, hi, hfree i h hi]

/-- A generator whose unitary estimate uses only coordinates kept by the projection. -/
structure Guard (axes : Fin s ↪ Fin 13) (removed : Fin s) where
  expression : Expr s
  strict : Bool
  valid : ∀ U (y z : Fin s → ℝ), (∀ i, 0 ≤ y i) → within axes U y →
    (∀ i, i ≠ removed → z i = y i) →
    0 ≤ expression.value z ∧ (strict = true → 0 < expression.value z)

variable {axes : Fin s ↪ Fin 13} {removed : Fin s}

private def Guard.ofLocal (expr : Expr s) (strict : Bool) (f : Fin 3 ↪ Fin s)
    (hf : ∀ i, f i ≠ removed) (g : ℝ → ℝ → ℝ → ℝ)
    (value_eq : ∀ z, expr.value z = g (z (f 0)) (z (f 1)) (z (f 2)))
    (valid : ∀ U y, (∀ i, 0 ≤ y i) → within axes U y →
      0 ≤ expr.value y ∧ (strict = true → 0 < expr.value y)) : Guard axes removed where
  expression := expr
  strict := strict
  valid U y z hy hc hs := by
    rw [value_eq z, hs _ (hf 0), hs _ (hf 1), hs _ (hf 2), ← value_eq y]
    exact valid U y hy hc

def Guard.dcf (r : Fin 24) (f : Fin 3 ↪ Fin s)
    (hf : ∀ i, axis r (dcfLabels i) = axes (f i)) (hs : ∀ i, f i ≠ removed) : Guard axes removed :=
  .ofLocal (FiveChamberGenerators.dcf f) false f hs FiveChamberCosts.joint (dcf_value f) fun U y hy hc =>
    ⟨FiveChamberGenerators.dcf_nonneg U axes r f hf y hy hc, fun h => by cases h⟩

private def shifted (spectral : Bool) (f : Fin 3 ↪ Fin s) : Expr s :=
  if spectral then
    let a := coordinate (f 0)
    let b := coordinate (f 1)
    let c := coordinate (f 2)
    let one := constant 1
    let aa := Expr.mul a a
    .add (.add one a)
      (.add (.mul (.add (.add one a) aa) (.add b c)) (.mul (.mul (sub (.add one a) (scale 2 aa)) b) c))
  else crossed f

private theorem shifted_value (spectral : Bool) (f : Fin 3 ↪ Fin s) (x : Fin s → ℝ) :
    (shifted spectral f).value x = SixDisjointCosts.shiftedFactor spectral (x (f 0)) (x (f 1)) (x (f 2)) := by
  cases spectral <;>
    simp [shifted, SixDisjointCosts.shiftedFactor, FiveFractionalBudget.spectralDff, Expr.value, pow_two, add_assoc]

private def Guard.ofShifted (spectral : Bool) (f : Fin 3 ↪ Fin s) (hs : ∀ i, f i ≠ removed)
    (h : ∀ U y, (∀ i, 0 ≤ y i) → within axes U y →
      0 < SixDisjointCosts.shiftedFactor spectral (y (f 0)) (y (f 1)) (y (f 2))) : Guard axes removed :=
  .ofLocal (shifted spectral f) true f hs (SixDisjointCosts.shiftedFactor spectral) (shifted_value spectral f)
    fun U y hy hc => by
      have hp : 0 < (shifted spectral f).value y := by rw [shifted_value]; exact h U y hy hc
      exact ⟨hp.le, fun _ => hp⟩

def Guard.dff (spectral : Bool) (r : Fin 24) (f : Fin 3 ↪ Fin s)
    (hf : ∀ i, axis r (dffLabels i) = axes (f i)) (hs : ∀ i, f i ≠ removed) : Guard axes removed :=
  .ofShifted spectral f hs fun U y hy hc => by
    have hp := FiveChamberGenerators.dff_pos U axes r f hf y hy hc
    rw [crossed_value] at hp
    cases spectral
    · exact hp
    · exact SixDisjointCosts.spectral_pos_of_crossed (hy _) (hy _) (hy _) hp

def Guard.cff (spectral : Bool) (r : Fin 24) (f : Fin 3 ↪ Fin s)
    (hf : ∀ i, axis r (SixCrossedCosts.cffLabels i) = axes (f i)) (hs : ∀ i, f i ≠ removed) : Guard axes removed :=
  .ofShifted spectral f hs fun U y hy hc => SixCrossedCosts.cff_pos U spectral axes r f hf y hy hc

def Guard.slack (i j : Fin s) (hi : (axes i).val < 3) (hj : (axes j).val < 3) (hij : i ≠ j)
    (hi' : i ≠ removed) (hj' : j ≠ removed) : Guard axes removed where
  expression := FiveChamberGenerators.slack i j
  strict := true
  valid U y z hy hc hs := by
    have he : (FiveChamberGenerators.slack i j).value z = (FiveChamberGenerators.slack i j).value y := by
      simp only [FiveChamberGenerators.slack, FiveChamberCertificate.sub_value, Expr.value, coordinate_value,
        constant_value, hs i hi', hs j hj']
    rw [he]
    have hp := FiveChamberGenerators.slack_pos U axes i j hi hj hij y hy hc
    exact ⟨hp.le, fun _ => hp⟩

def Guard.mul (a b : Guard axes removed) : Guard axes removed where
  expression := .mul a.expression b.expression
  strict := a.strict && b.strict
  valid U y z hy hc hs := by
    obtain ⟨ha, hap⟩ := a.valid U y z hy hc hs
    obtain ⟨hb, hbp⟩ := b.valid U y z hy hc hs
    refine ⟨mul_nonneg ha hb, ?_⟩
    intro h
    have hh := Bool.and_eq_true_iff.mp h
    exact mul_pos (hap hh.1) (hbp hh.2)

private def fastCheck (p : Expr s) (g : Fin n → Guard axes removed) (c : Certificate s n) : Bool :=
  let weight := fun i => c.commonFactors.foldr
    (fun f rest => Expr.mul (.table f) rest) (.table (c.weights i))
  positiveCoefficients c.multiplier &&
    (c.commonFactors.all positiveCoefficients &&
      (decide (∀ i, (c.weights i).all (fun t => decide (0 ≤ t.coefficient)) = true) &&
        (decide (0 ≤ c.anchor) &&
          ((decide (0 < c.anchor) || decide (∃ i, (g i).strict = true ∧ positiveCoefficients (c.weights i) = true)) &&
            RecursiveRadixValue.check c.degrees c.bits (CompactChamberCertificate.remainder
              p (.table c.multiplier) weight (fun i => (g i).expression) c.anchor)))))

private theorem fastCheck_eq (p : Expr s) (g : Fin n → Guard axes removed) (c : Certificate s n) :
    fastCheck p g c = CompactChamberTable.checkExpression p (fun i => (g i).expression) (fun i => (g i).strict) c := by
  simp only [fastCheck, RecursiveRadixValue.check_eq]
  rfl

/-- Check the sign of a homogeneous numerator in the rescaled coordinates. -/
def check (p : Fin s) (D : ℕ) (g : Fin n → Guard axes removed) (cert : Certificate s n) : Bool :=
  cert.sectionTable.all (fun t => decide (∑ i, t.powers i ≤ D)) &&
    fastCheck (homogeneousNumerator (chart p removed) D cert.sectionTable) g cert

theorem positive (p : Fin s) (hpq : p ≠ removed)
    (haxes : (axes p = 0 ∧ axes removed = 1) ∨ (axes p = 1 ∧ axes removed = 0))
    (hfree : ∀ i, i ≠ p → i ≠ removed → 3 ≤ (axes i).val)
    (D : ℕ) (g : Fin n → Guard axes removed) (cert : Certificate s n)
    (h : check p D g cert = true) : PositiveOnBudget axes cert.sectionTable := by
  intro U x hx hc
  obtain ⟨z, y, hrep, hz, hy, hb, hs⟩ := normalized axes p removed hpq haxes hfree U x hx hc
  simp only [check, fastCheck_eq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hv := fun i => (g i).valid U y z hy hb hs
  have hpos := CompactChamberTable.expression_pos _ _ _ cert h.2 z hz (fun i => (hv i).1) (fun i => (hv i).2)
  rw [homogeneousNumerator_value _ _ _ hrep _ _ h.1] at hpos
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact (mul_pos_iff_of_pos_left (pow_pos hrep.1 _)).mp hpos

def directCheck (g : Fin n → Guard axes removed) (cert : Certificate s n) : Bool :=
  fastCheck (.table cert.sectionTable) g cert

theorem positive_direct (g : Fin n → Guard axes removed) (cert : Certificate s n)
    (h : directCheck g cert = true) :
    PositiveOnBudget axes cert.sectionTable := by
  intro U x hx hc
  have hv := fun i => (g i).valid U x x hx hc (fun _ _ => rfl)
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  rw [directCheck, fastCheck_eq] at h
  exact CompactChamberTable.expression_pos _ _ _ cert h x hx (fun i => (hv i).1) (fun i => (hv i).2)

end OMA.MDO4.PrincipalCrossedProjectedCone
