import MDO4.TwoPrincipalTriangleCertificate
import Mathlib.Analysis.Convex.PathConnected

/-! An ordered square-root triangle is parametrized by a ratio, a product and one open coordinate. -/

namespace OMA.MDO4.TwoPrincipalTriangleParameters

open Matrix Set TwoPrincipalTriangleCertificate
open LaurentSection (Represents scalarProduct)
open SectionExpression (Expr)
open FiveChamberCertificate (constant_value coordinate_value)
open FiveChamberCoordinates (power_value)
open scoped BigOperators

noncomputable section

abbrev Coordinates := Fin 6 → ℝ

def domain : Set Coordinates := {z | 0 ≤ z 0 ∧ ∀ i : Fin 6, i ≠ 0 → 0 < z i}

abbrev Parameters := (domain : Set Coordinates)

theorem nonneg (z : Parameters) (i : Fin 6) : 0 ≤ z.val i := by
  by_cases h : i = 0
  · rw [h]
    exact z.property.1
  · exact (z.property.2 i h).le

private theorem domain_convex : Convex ℝ domain := by
  apply convex_iff_forall_pos.mpr
  intro u hu v hv a b ha hb _
  refine ⟨?_,fun i hi => ?_⟩
  · change 0 ≤ a*u 0+b*v 0
    exact add_nonneg (mul_nonneg ha.le hu.1) (mul_nonneg hb.le hv.1)
  · change 0 < a*u i+b*v i
    exact add_pos (mul_pos ha (hu.2 i hi)) (mul_pos hb (hv.2 i hi))

instance : PreconnectedSpace Parameters :=
  isPreconnected_iff_preconnectedSpace.mp (domain_convex.isPathConnected
    ⟨fun _ => 1,zero_le_one,fun _ _ => zero_lt_one⟩).isConnected.isPreconnected

def ratio (z : Coordinates) : ℝ := 1+z 0
def prProduct (z : Coordinates) : ℝ := z 1/(1+z 1)
def a (z : Coordinates) : ℝ := prProduct z*ratio z
def b (z : Coordinates) : ℝ := prProduct z/ratio z
def c (z : Coordinates) : ℝ := prProduct z*((z 0)^2/ratio z + 4*(z 2)/(1+z 2))

def input (z : Coordinates) : Coordinates := ![a z,b z,c z,z 3,z 4,z 5]

def gapDiscriminant (x : Coordinates) : ℝ :=
  (x 0)^2+(x 1)^2+(x 2)^2-2*(x 0*x 1+x 0*x 2+x 1*x 2)

theorem product_pos (z : Parameters) : 0 < prProduct z.val :=
  div_pos (z.property.2 1 (by decide)) (add_pos zero_lt_one (z.property.2 1 (by decide)))

theorem ratio_pos (z : Parameters) : 0 < ratio z.val := add_pos_of_pos_of_nonneg zero_lt_one (nonneg z 0)

theorem input_pos (z : Parameters) (i : Fin 6) : 0 < input z.val i := by
  fin_cases i
  · exact mul_pos (product_pos z) (ratio_pos z)
  · exact div_pos (product_pos z) (ratio_pos z)
  · have hv : 0 < z.val 2 := z.property.2 2 (by decide)
    exact mul_pos (product_pos z) (add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) (ratio_pos z).le)
      (div_pos (mul_pos (by norm_num) hv) (add_pos zero_lt_one hv)))
  · exact z.property.2 3 (by decide)
  · exact z.property.2 4 (by decide)
  · exact z.property.2 5 (by decide)

theorem continuous_input : Continuous (fun z : Parameters => input z.val) := by
  have h (i : Fin 6) : Continuous (fun z : Parameters => z.val i) := (continuous_apply i).comp continuous_subtype_val
  have hP : Continuous (fun z : Parameters => prProduct z.val) :=
    (h 1).div (continuous_const.add (h 1)) (fun z => (add_pos zero_lt_one (z.property.2 1 (by decide))).ne')
  have hU : Continuous (fun z : Parameters => ratio z.val) := continuous_const.add (h 0)
  have hc : Continuous (fun z : Parameters => c z.val) := by
    have h₁ := (h 0).pow 2 |>.div hU (fun z => (ratio_pos z).ne')
    have h₂ : Continuous (fun z : Parameters => 4*z.val 2/(1+z.val 2)) :=
      (continuous_const.mul (h 2)).div (continuous_const.add (h 2))
        (fun z => (add_pos zero_lt_one (z.property.2 2 (by decide))).ne')
    exact hP.mul (h₁.add h₂)
  apply continuous_pi
  intro i
  fin_cases i
  · exact hP.mul hU
  · exact hP.div hU (fun z => (ratio_pos z).ne')
  · exact hc
  · exact h 3
  · exact h 4
  · exact h 5

theorem input_discriminant_neg (z : Parameters) : gapDiscriminant (input z.val) < 0 := by
  let p := prProduct z.val
  let v := z.val 2
  have hU := (ratio_pos z).ne'
  have hv := z.property.2 2 (by decide)
  have hDen := (add_pos zero_lt_one hv).ne'
  have he : gapDiscriminant (input z.val) = -16 * p^2*v/(1+v)^2 := by
    change (a z.val)^2+(b z.val)^2+(c z.val)^2 -
      2*(a z.val*b z.val+a z.val*c z.val+b z.val*c z.val) = _
    simp only [a,b,c,p,v]
    field_simp [hU,hDen]
    unfold ratio
    ring
  rw [he]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num)
    (sq_pos_of_pos (product_pos z))) hv) (sq_pos_of_ne_zero hDen)

private theorem fraction (p : ℝ) (hp : p < 1) : (p/(1-p))/(1+p/(1-p)) = p := by
  have h : 1+p/(1-p) = 1/(1-p) := by
    field_simp [(sub_pos.mpr hp).ne']
    ring
  rw [h]
  field_simp [(sub_pos.mpr hp).ne']

/-- Every ordered positive triangle with `ab < 1` is represented by the chart. -/
theorem present (x : Coordinates) (hx : ∀ i, 0 < x i) (horder : x 1 ≤ x 0) (hab : x 0*x 1 < 1)
    (hdisc : gapDiscriminant x < 0) : ∃ z : Parameters, input z.val = x := by
  let p := Real.sqrt (x 0*x 1)
  have hp : 0 < p := Real.sqrt_pos.mpr (mul_pos (hx 0) (hx 1))
  have hp₂ : p^2 = x 0*x 1 := Real.sq_sqrt (mul_nonneg (hx 0).le (hx 1).le)
  have hp₁ : p < 1 := (sq_lt_sq₀ hp.le zero_le_one).mp (by simpa only [hp₂,one_pow] using hab)
  let U := x 0/p
  have hU : 1 ≤ U := by
    apply (le_div_iff₀ hp).mpr
    rw [one_mul]
    apply (sq_le_sq₀ hp.le (hx 0).le).mp
    rw [hp₂]
    nlinarith only [mul_le_mul_of_nonneg_left horder (hx 0).le]
  have hUp : 0 < U := zero_lt_one.trans_le hU
  have hLeft : p*U = x 0 := by dsimp [U]; field_simp [hp.ne']
  have hRight : p/U = x 1 := by
    apply (div_eq_iff hUp.ne').mpr
    dsimp only [U]
    field_simp [hp.ne']
    nlinarith only [hp₂]
  have hD : |x 2-x 0-x 1| < 2*p := by
    apply (sq_lt_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) hp.le)).mp
    rw [sq_abs]
    unfold gapDiscriminant at hdisc
    nlinarith only [hdisc,hp₂]
  have ⟨hlo,hhi⟩ := abs_lt.mp hD
  let top := x 2-x 0-x 1+2*p
  let bottom := x 0+x 1+2*p-x 2
  have htop : 0 < top := by dsimp only [top]; linarith only [hlo]
  have hbottom : 0 < bottom := by dsimp only [bottom]; linarith only [hhi]
  let v := top/bottom
  have hv : 0 < v := div_pos htop hbottom
  have hvEq : v/(1+v) = top/(4*p) := by
    have he : 1+v = (4*p)/bottom := by
      dsimp only [v]
      field_simp [hbottom.ne']
      dsimp only [top,bottom]
      ring
    rw [he]
    dsimp only [v]
    field_simp [hp.ne',hbottom.ne']
  let z : Parameters := ⟨![U-1,p/(1-p),v,x 3,x 4,x 5], by
    refine ⟨sub_nonneg.mpr hU,?_⟩
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact div_pos hp (sub_pos.mpr hp₁)
    · exact hv
    · exact hx 3
    · exact hx 4
    · exact hx 5⟩
  have hRatio : ratio z.val = U := by change 1+(U-1) = U; ring
  have hProduct : prProduct z.val = p := fraction p hp₁
  have hShape : (U-1)^2/U = U+1/U-2 := by field_simp [hUp.ne']; ring
  refine ⟨z,?_⟩
  funext i
  fin_cases i
  · change a z.val = x 0
    rw [a,hRatio,hProduct,hLeft]
  · change b z.val = x 1
    rw [b,hRatio,hProduct,hRight]
  · change c z.val = x 2
    rw [c,hRatio,hProduct]
    change p*((U-1)^2/U+4*v/(1+v)) = x 2
    rw [hShape,show 4*v/(1+v) = 4*(v/(1+v)) by ring,hvEq]
    calc
      _ = p*U+p/U-2*p+top := by field_simp [hp.ne',hUp.ne']
      _ = _ := by rw [hLeft,hRight]; dsimp only [top]; ring
  · rfl
  · rfl
  · rfl

private theorem vDen_pos (mode : Fin 3) (z : Coordinates) (hz : 0 ≤ z 2) : 0 < (vDen mode).value z := by
  unfold vDen
  split
  · simpa only [Expr.value,constant_value,coordinate_value,Int.cast_one] using add_pos_of_pos_of_nonneg zero_lt_one hz
  · simp

private theorem vNum_nonneg (mode : Fin 3) (z : Coordinates) (hz : 0 ≤ z 2) : 0 ≤ (vNum mode).value z := by
  unfold vNum
  split
  · simpa only [Expr.value,constant_value,coordinate_value,Int.cast_one] using add_nonneg zero_le_one hz
  · simpa only [coordinate_value] using hz

def replaceV (mode : Fin 3) (z : Coordinates) : Coordinates :=
  ![z 0,z 1,(vNum mode).value z/(vDen mode).value z,z 3,z 4,z 5]

theorem replaceV_zero (z : Coordinates) : replaceV 0 z = z := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · change (vNum 0).value z/(vDen 0).value z = z 2
    norm_num [vNum,vDen,show (0 : Fin 3) ≠ 2 by decide,show (0 : Fin 3) ≠ 1 by decide]
  · rfl
  · rfl
  · rfl

theorem replaceV_small (z : Coordinates) (hv : z 2 < 1) :
    replaceV 1 ![z 0,z 1,z 2/(1-z 2),z 3,z 4,z 5] = z := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · let w : Coordinates := ![z 0,z 1,z 2/(1-z 2),z 3,z 4,z 5]
    change (vNum 1).value w/(vDen 1).value w = z 2
    norm_num [vNum,vDen,Expr.value,show (1 : Fin 3) ≠ 2 by decide]
    change (z 2/(1-z 2))/(1+z 2/(1-z 2)) = z 2
    have he : 1+z 2/(1-z 2) = 1/(1-z 2) := by field_simp [(sub_pos.mpr hv).ne']; ring
    rw [he]
    field_simp [(sub_pos.mpr hv).ne']
  · rfl
  · rfl
  · rfl

theorem replaceV_large (z : Coordinates) : replaceV 2 ![z 0,z 1,z 2-1,z 3,z 4,z 5] = z := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · let w : Coordinates := ![z 0,z 1,z 2-1,z 3,z 4,z 5]
    change (vNum 2).value w/(vDen 2).value w = z 2
    norm_num [vNum,vDen,Expr.value,show (2 : Fin 3) ≠ 1 by decide]
    change 1+(z 2-1) = z 2
    ring
  · rfl
  · rfl
  · rfl

private theorem vSum_value (mode : Fin 3) (z : Coordinates) :
    (vSum mode).value z = (vNum mode).value z+(vDen mode).value z := rfl

private theorem triangleNum_value (mode : Fin 3) (z : Coordinates) :
    (triangleNum mode).value z = (z 0)^2*((vNum mode).value z+(vDen mode).value z)+
      4*((1+z 0)*(vNum mode).value z) := by
  simp [triangleNum,semiaxis,vSum,Expr.value]

theorem triangle_rep (mode : Fin 3) (z : Coordinates) (hz : ∀ i, 0 ≤ z i) :
    Represents (triangle mode) (input (replaceV mode z)) z := by
  let n := (vNum mode).value z
  let d := (vDen mode).value z
  have hn : 0 ≤ n := vNum_nonneg mode z (hz 2)
  have hd : 0 < d := vDen_pos mode z (hz 2)
  have hV : 0 < n+d := add_pos_of_nonneg_of_pos hn hd
  have hU : 0 < 1+z 0 := add_pos_of_pos_of_nonneg zero_lt_one (hz 0)
  have hY : 0 < 1+z 1 := add_pos_of_pos_of_nonneg zero_lt_one (hz 1)
  have hND : 1+n/d = (n+d)/d := by field_simp [hd.ne']; ring
  have ha : a (replaceV mode z)*(1+z 1) = (1+z 0)*z 1 := by
    change (z 1/(1+z 1)*(1+z 0))*(1+z 1) = _
    field_simp [hY.ne']
  have hb : b (replaceV mode z)*((1+z 0)*(1+z 1)) = z 1 := by
    change z 1/(1+z 1)/(1+z 0)*((1+z 0)*(1+z 1)) = _
    field_simp [hU.ne',hY.ne']
  have hc : c (replaceV mode z)*((1+z 0)*((1+z 1)*(n+d))) =
      z 1*((z 0)^2*(n+d)+4*((1+z 0)*n)) := by
    change z 1/(1+z 1)*((z 0)^2/(1+z 0)+4*(n/d)/(1+n/d))*((1+z 0)*((1+z 1)*(n+d))) = _
    rw [hND]
    field_simp [hU.ne',hY.ne',hV.ne',hd.ne']
  constructor
  · intro i
    fin_cases i <;> norm_num [triangle,scalarProduct,semiaxis,productDen,vSum_value,
      triangleNum_value,Expr.value,Fin.prod_univ_succ,Matrix.cons_val_succ',Matrix.cons_val_zero'] <;>
      first | exact hY | exact mul_pos hU hY | exact mul_pos hU (mul_pos hY hV)
  · intro i
    fin_cases i <;> norm_num [triangle,scalarProduct,semiaxis,productDen,vSum_value,
      triangleNum_value,Expr.value,Fin.prod_univ_succ,Matrix.cons_val_succ',Matrix.cons_val_zero'] <;>
      first | exact ha | exact hb | exact hc | rfl

theorem triangle_scale_pos (mode : Fin 3) (z : Coordinates) (hz : ∀ i, 0 ≤ z i) (s t u : ℕ) :
    0 < scalarProduct (triangle mode) z ![s,0,t,u,0,0,0,0] := by
  have hV : 0 < (vSum mode).value z := by
    rw [vSum_value]
    exact add_pos_of_nonneg_of_pos (vNum_nonneg mode z (hz 2)) (vDen_pos mode z (hz 2))
  have hU : 0 < 1+z 0 := add_pos_of_pos_of_nonneg zero_lt_one (hz 0)
  have hY : 0 < 1+z 1 := add_pos_of_pos_of_nonneg zero_lt_one (hz 1)
  norm_num [triangle,scalarProduct,semiaxis,productDen,Expr.value,Fin.prod_univ_succ,
    Matrix.cons_val_succ',Matrix.cons_val_zero']
  positivity

end

end OMA.MDO4.TwoPrincipalTriangleParameters
