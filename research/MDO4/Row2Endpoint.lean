import MDO4.Row2EndpointData

/-! The two scalar endpoint charts for the original section 2 polynomial. -/
namespace OMA.MDO4.Row2Endpoint

open Row2EndpointData
open SectionExpression (Expr)
open FiveChamberCertificate (coordinate_value constant_value)
open LaurentSection (scalarProduct)
open SectionPolynomial (value)
open scoped BigOperators

private def point (w : Fin 3 → ℝ) (x y : ℝ) : Fin 5 → ℝ := ![w 0,w 1,w 2,x,y]

private theorem point_first (w : Fin 3 → ℝ) (x y : ℝ) : point w x y ∘ firstThree = w := by
  funext i
  fin_cases i <;> rfl

private theorem high_values (j : Fin 4) (w : Fin 3 → ℝ) (x y a b c : ℝ)
    (h : ProjectiveSection.Represents (principal j) ![a,b,c] w) :
    let R := (principal j).denominator.value w
    let W := 1+y
    let K := R*a*W+y*R
    let V := (1+x)*R*W
    (fun i => (factors j true i).value (point w x y)) =
      ![R*a,R*b,R*c,R,W,K,V,y,(K+V)*(K+R*W),x] := by
  dsimp only
  have hcomp : (![w 0,w 1,w 2,x,y] : Fin 5 → ℝ) ∘ firstThree = w := point_first w x y
  funext i
  fin_cases i <;>
    simp [factors,Expr.value,extend_value,hcomp,coordinate_value,constant_value,point,h.2]

private theorem large_values (j : Fin 4) (w : Fin 3 → ℝ) (x y a b c : ℝ)
    (h : ProjectiveSection.Represents (principal j) ![a,b,c] w) :
    let R := (principal j).denominator.value w
    let D := 1+x+y
    let E := 1+y
    let K := R*a*D+R*(x+2*y+x*y+y*y)
    (fun i => (factors j false i).value (point w x y)) =
      ![R*a,R*b,R*c,R,E,K,D,E,(1+D)*(R*(1+E)+R*a),1] := by
  dsimp only
  have hcomp : (![w 0,w 1,w 2,x,y] : Fin 5 → ℝ) ∘ firstThree = w := point_first w x y
  funext i
  fin_cases i <;>
    simp [factors,Expr.value,extend_value,hcomp,coordinate_value,constant_value,point,h.2]

private lemma point_nonneg (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : ∀ i, 0 ≤ point w x y i := by
  intro i
  fin_cases i
  · exact hw 0
  · exact hw 1
  · exact hw 2
  · exact hx
  · exact hy

private theorem high_nonneg (j : Fin 4) (check : checked j true = true)
    (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) {a b c d e H A : ℝ}
    (hp : ProjectiveSection.Represents (principal j) ![a,b,c] w)
    (ha : 0 < a) (he : 0 ≤ e) (he' : e < 1) (hH : 0 < H)
    (hde : H = d*(e+a)-1) (hA : A = (1+d)*(1+e+a)) :
    0 ≤ value ![a,b,c,d,e,A/H] terms := by
  let y := e/(1-e)
  let z := point w H y
  let R := (principal j).denominator.value w
  let W := 1+y
  let K := R*a*W+y*R
  let V := (1+H)*R*W
  have hy : 0 ≤ y := div_nonneg he (sub_nonneg.mpr he'.le)
  have hr : 0 < R := hp.1
  have hW : 0 < W := by dsimp [W]; positivity
  have hew : e*W = y := by
    dsimp [W,y]
    field_simp [(sub_pos.mpr he').ne']
    ring
  have hk : K = R*W*(e+a) := by
    unfold K
    rw [← hew]
    ring
  have hkpos : 0 < K := hk.symm ▸ mul_pos (mul_pos hr hW) (add_pos_of_nonneg_of_pos he ha)
  have hv : d*K = V := by rw [hk]; dsimp [V]; rw [hde]; ring
  have hf : (A/H)*(R*W*K*H) = (K+V)*(K+R*W) := by
    rw [← hv,hk,hA]
    field_simp [hH.ne']
    ring
  have hvectors := high_values j w H y a b c hp
  change (fun i => (factors j true i).value z) = ![R*a,R*b,R*c,R,W,K,V,y,(K+V)*(K+R*W),H] at hvectors
  have hprod (n : Fin 10 → ℕ) : scalarProduct (chart j true) z n =
      ∏ i, (![R*a,R*b,R*c,R,W,K,V,y,(K+V)*(K+R*W),H] : Fin 10 → ℝ) i^n i := by
    change (∏ i, (factors j true i).value z^n i) = _
    exact Finset.prod_congr rfl (fun i _ => congrArg (· ^ n i) (congrFun hvectors i))
  have hrep : LaurentSection.Represents (chart j true) ![a,b,c,d,e,A/H] z := by
    constructor
    · intro i
      fin_cases i <;> rw [hprod] <;> norm_num [chart,Fin.prod_univ_succ] <;> positivity
    · intro i
      fin_cases i <;> rw [hprod,hprod] <;>
        norm_num [chart,Fin.prod_univ_succ,Row2EndpointData.numeratorIndex]
      all_goals first | exact hew | exact hv | linear_combination hf | ring
  have hclear : 0 < scalarProduct (chart j true) z (clearing true) := by
    rw [hprod]
    norm_num [clearing,Fin.prod_univ_succ]
    positivity
  have hsign := nonneg_of_check j true check z (point_nonneg w hw hH.le hy)
  rw [numerator,LaurentSection.cleared_value _ _ _ _ _ hrep (term_bound j true)] at hsign
  exact (mul_nonneg_iff_of_pos_left hclear).mp hsign

private theorem large_nonneg (j : Fin 4) (check : checked j false = true)
    (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) {a b c d e H A : ℝ}
    (hp : ProjectiveSection.Represents (principal j) ![a,b,c] w)
    (he : 1 ≤ e) (hed : e ≤ d) (hH : 0 < H)
    (hde : H = d*(e+a)-1) (hA : A = (1+d)*(1+e+a)) :
    0 ≤ value ![a,b,c,d,e,A/H] terms := by
  let x := d-e
  let y := e-1
  let z := point w x y
  let R := (principal j).denominator.value w
  have hr : 0 < R := hp.1
  have hx : 0 ≤ x := sub_nonneg.mpr hed
  have hy : 0 ≤ y := sub_nonneg.mpr he
  have hk : R*a*(1+x+y)+R*(x+2*y+x*y+y*y) = R*H := by dsimp [x,y]; rw [hde]; ring
  have hD : 1+x+y = d := by dsimp [x,y]; ring
  have hE : 1+y = e := by dsimp [y]; ring
  have hf : A/H*(R*H) = (1+d)*(R*(1+e)+R*a) := by rw [hA]; field_simp [hH.ne']
  have hvectors := large_values j w x y a b c hp
  dsimp only at hvectors
  rw [hk,hD,hE] at hvectors
  change (fun i => (factors j false i).value z) = ![R*a,R*b,R*c,R,e,R*H,d,e,(1+d)*(R*(1+e)+R*a),1] at hvectors
  have hprod (n : Fin 10 → ℕ) : scalarProduct (chart j false) z n =
      ∏ i, (![R*a,R*b,R*c,R,e,R*H,d,e,(1+d)*(R*(1+e)+R*a),1] : Fin 10 → ℝ) i^n i := by
    change (∏ i, (factors j false i).value z^n i) = _
    exact Finset.prod_congr rfl (fun i _ => congrArg (· ^ n i) (congrFun hvectors i))
  have hrep : LaurentSection.Represents (chart j false) ![a,b,c,d,e,A/H] z := by
    constructor
    · intro i
      fin_cases i <;> rw [hprod] <;> norm_num [chart,Fin.prod_univ_succ] <;> positivity
    · intro i
      fin_cases i <;> rw [hprod,hprod] <;>
        norm_num [chart,Fin.prod_univ_succ,Row2EndpointData.numeratorIndex]
      all_goals first | exact hf | ring
  have hclear : 0 < scalarProduct (chart j false) z (clearing false) := by
    rw [hprod]
    norm_num [clearing,Fin.prod_univ_succ]
    positivity
  have hsign := nonneg_of_check j false check z (point_nonneg w hw hx hy)
  rw [numerator,LaurentSection.cleared_value _ _ _ _ _ hrep (term_bound j false)] at hsign
  exact (mul_nonneg_iff_of_pos_left hclear).mp hsign

/-- Above the product threshold, the right endpoint of the allowed interval has nonnegative value. -/
theorem value_at_endpoint (checks : ∀ (j : Fin 4) (high : Bool), checked j high = true)
    (j : Fin 4) (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) {a b c d e H A : ℝ}
    (hp : ProjectiveSection.Represents (principal j) ![a,b,c] w)
    (ha : 0 < a) (he : 0 ≤ e) (hed : e ≤ d) (hH : 0 < H)
    (hde : H = d*(e+a)-1) (hA : A = (1+d)*(1+e+a)) :
    0 ≤ value ![a,b,c,d,e,A/H] terms := by
  by_cases h : e < 1
  · exact high_nonneg j (checks j true) w hw hp ha he h hH hde hA
  · exact large_nonneg j (checks j false) w hw hp (le_of_not_gt h) hed hH hde hA

end OMA.MDO4.Row2Endpoint
