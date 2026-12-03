import MDO4.PairedMatchingReference
import MDO4.PrincipalTriangleCertificate
import MDO4.SectionBudget

/-! Two paired matching discriminants and their cyclic images constrain the three-principal section. -/
namespace OMA.MDO4.PairedPrincipalSpectral

open Matrix SpectralCubic
open PairedMatchingDiscriminant (discriminant)
open PairedMatchingReference (scoreDiscriminant)
open PrincipalTriangleCertificate (axes rotate)
open BlockGapCoordinates (ordinary exceptional ordinaryInt exceptionalInt)
open BlockGapRelabel (Mat rankTwoGap)
open RelaxedOrders (permutation)
open SectionExpression (Expr)
open FiveChamberCertificate (constant coordinate sub)
open FiveChamberCoordinates (power)
open scoped BigOperators Matrix

private def base {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  1+x 3+x 4+x 5+x 3*x 4+x 3*x 5+x 4*x 5

def K {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  base x+x 0*x 1+x 0*x 2+x 1*x 2-x 0*x 4-x 1*x 5-x 2*x 3

def P {R : Type*} [CommRing R] (x : Fin 6 → R) : R := base x+x 0*x 1*x 2

private def r₁ (b : Bool) (x : Fin 6 → ℝ) : ℝ :=
  if b then x 2*(x 1-x 3)*(x 0*x 1+x 3) else x 2*(x 0-x 3)*(x 3+1)

private def r₂ (b : Bool) (x : Fin 6 → ℝ) : ℝ :=
  if b then x 0*(x 2-x 4)*(x 4+1) else x 0*(x 1-x 4)*(x 1*x 2+x 4)

def delta (b : Bool) (x : Fin 6 → ℝ) : ℝ :=
  let S := x 3+x 4+1
  discriminant ((x 1-S)*P x+S*K x) (r₁ b x) (r₂ b x)

def deltaExpr (b : Bool) (x : Fin 6 → Expr 6) : Expr 6 :=
  let a := x 0
  let b₀ := x 1
  let c := x 2
  let d := x 3
  let e := x 4
  let f := x 5
  let S := Expr.add (.add d e) (constant 1)
  let U := Expr.add (.add (.add S f) (.mul d e)) (.mul f (.add d e))
  let p := Expr.add U (.mul (.mul a b₀) c)
  let k := sub (.add (.add (.add U (.mul a b₀)) (.mul a c)) (.mul b₀ c))
    (.add (.add (.mul a e) (.mul b₀ f)) (.mul c d))
  let X := Expr.add (.mul (sub b₀ S) p) (.mul S k)
  let Y := if b then Expr.mul (.mul c (sub b₀ d)) (.add (.mul a b₀) d)
    else Expr.mul (.mul c (sub a d)) (.add d (constant 1))
  let Z := if b then Expr.mul (.mul a (sub c e)) (.add e (constant 1))
    else Expr.mul (.mul a (sub b₀ e)) (.add (.mul b₀ c) e)
  sub (.add (.add (power X 2) (power Y 2)) (power Z 2))
    (.mul (constant 2) (.add (.add (.mul X Y) (.mul X Z)) (.mul Y Z)))

theorem deltaExpr_value (b : Bool) (x : Fin 6 → Expr 6) (z : Fin 6 → ℝ) :
    (deltaExpr b x).value z = delta b (fun i => (x i).value z) := by
  cases b <;>
    simp [deltaExpr, delta, r₁, r₂, discriminant, base, K, P, Expr.value,
      FiveChamberCertificate.sub_value, FiveChamberCertificate.constant_value] <;> ring

def gap (x : Fin 6 → ℝ) (p : Fin 24) : ℝ := exceptional p + ∑ i, x i * ordinary (axes i) p

def score (m : ℝ) (x : Fin 6 → ℝ) (p : Fin 24) : ℝ := m - gap x p

private theorem axes_eq : (axes : Fin 6 → Fin 13) = ![0,1,2,7,9,12] := by decide +kernel

set_option maxHeartbeats 12000000 in
private theorem gap_vector (a b c d e f : ℝ) :
    gap ![a,b,c,d,e,f] = ![a+b+c+2,a+e+1,c+d+1,d+e+1,0,b+1,a+1,a,0,0,0,1,
      d+f+1,d,b+f+1,0,b,0,f,0,e+f+1,c+1,e,c] := by
  funext p
  fin_cases p <;>
    simp only [gap,axes_eq,ordinary,ordinaryInt,exceptional,exceptionalInt,Fin.sum_univ_six,
      Matrix.cons_val_succ',Matrix.cons_val_zero',Matrix.cons_val] <;> norm_num <;> ring

private theorem coefficient_vector (a b c d e f : ℝ) :
    gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex =
      ![a+b+c+2,a+e+1,c+d+1,d+e+1,0,a+1,a,0,0,0,d+f+1,d,b,f] := by
  rw [gap_vector]
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 95000000 in
set_option maxRecDepth 16000 in
private theorem coefficient_invariants (a b c d e f : ℝ) :
    quadratic (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) = 2*K ![a,b,c,d,e,f] ∧
    cubic (gap ![a,b,c,d,e,f] ∘ SpectralMatching.basisIndex) = 6*P ![a,b,c,d,e,f] := by
  rw [coefficient_vector]
  constructor <;> simp [quadratic, cubic, polar, base, K, P, ones, SpectralMatching.hessian,
    Matrix.mulVec, dotProduct, SpectralMatching.sum14,Matrix.cons_val] <;> ring

theorem height_identity (A : Mat) (hA : A.rank ≤ 2) (m : ℝ) (x : Fin 6 → ℝ)
    (h : ∀ p, (products A p).re = score m x p) : m*K x = P x := by
  have hscore : (fun i => (coordinates A i).re) = m • (ones : Fin 14 → ℝ) -
      (gap x ∘ SpectralMatching.basisIndex) := by
    funext i
    simpa only [coordinates,ones,Pi.sub_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul,mul_one,score] using
      h (SpectralMatching.basisIndex i)
  have hc := (real_constraints_of_rank_le_two A hA).1
  rw [hscore,cubic_negShift] at hc
  have he : (![x 0,x 1,x 2,x 3,x 4,x 5] : Fin 6 → ℝ) = x := by funext i; fin_cases i <;> rfl
  obtain ⟨hK,hP⟩ := coefficient_invariants (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  rw [he] at hK hP
  rw [hK,hP] at hc
  nlinarith only [hc]

private def dualRow : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
private def dualCol : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

private def flipIndex : Fin 24 → Fin 24 :=
  ![23,22,2,3,8,9,17,16,4,5,10,11,12,13,18,19,7,6,14,15,20,21,1,0]

private theorem flip_correct : ∀ j, permutation (flipIndex j) =
    BlockGapRelabel.relabelPerm dualRow dualCol (permutation j) := by decide +kernel

private def flipped (b : Bool) (h : Fin 24 → ℝ) : Fin 24 → ℝ :=
  if b then h ∘ flipIndex else h

private def productIndex (h : Fin 24 → ℝ) (j : Fin 3) : ℝ :=
  PairedMatchingReference.rectangleValue h (![0,2,4] j) *
    PairedMatchingReference.rectangleValue h (![1,3,5] j)

private def productsFormula (b : Bool) (m : ℝ) (x : Fin 6 → ℝ) : Fin 3 → ℝ :=
  let S := x 3+x 4+1
  ![(m*(x 1-S)+S)*K x,r₁ b x,r₂ b x]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem paired_values (b : Bool) (m a b₀ c d e f : ℝ) (j : Fin 3) :
    productIndex (flipped b (score m ![a,b₀,c,d,e,f])) j = productsFormula b m ![a,b₀,c,d,e,f] j := by
  cases b <;> fin_cases j <;>
    simp only [productIndex, productsFormula, PairedMatchingReference.rectangleValue,
      PairedMatchingReference.cellValue, PairedMatchingReference.expansion, gap_vector, score, flipped,
      flipIndex, Function.comp_apply, r₁, r₂, K, base, Matrix.cons_val_succ', Matrix.cons_val_zero',
      Matrix.cons_val,Bool.false_eq_true,if_false,if_true,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil] <;> norm_num <;> ring

private theorem paired_discriminant (b : Bool) (m : ℝ) (x : Fin 6 → ℝ) (h : m*K x = P x) :
    scoreDiscriminant (flipped b (score m x)) = delta b x := by
  have he : (![x 0,x 1,x 2,x 3,x 4,x 5] : Fin 6 → ℝ) = x := by funext i; fin_cases i <;> rfl
  have hr (j : Fin 3) := paired_values b m (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) j
  rw [he] at hr
  change discriminant (productIndex _ 0) (productIndex _ 1) (productIndex _ 2) = _
  rw [hr 0,hr 1,hr 2]
  change discriminant ((m*(x 1-(x 3+x 4+1))+(x 3+x 4+1))*K x) (r₁ b x) (r₂ b x) = _
  rw [show (m*(x 1-(x 3+x 4+1))+(x 3+x 4+1))*K x =
    (x 1-(x 3+x 4+1))*P x+(x 3+x 4+1)*K x by linear_combination (x 1-(x 3+x 4+1))*h]
  rfl

/-- Both paired quantities are nonnegative on the real heights of rank-two products. -/
theorem delta_nonneg (A : Mat) (hA : A.rank ≤ 2) (m : ℝ) (x : Fin 6 → ℝ)
    (h : ∀ p, (products A p).re = score m x p) (b : Bool) : 0 ≤ delta b x := by
  rw [← paired_discriminant b m x (height_identity A hA m x h)]
  cases b
  · simpa only [flipped,Bool.false_eq_true,if_false,funext h] using
      PairedMatchingReference.nonneg_of_rank_two A hA
  · let B := A.submatrix dualRow dualCol
    have hB : B.rank ≤ 2 := (Matrix.rank_submatrix A dualRow dualCol).le.trans hA
    have he (j : Fin 24) : (products B j).re = flipped true (score m x) j := by
      change (∏ i, (A.submatrix dualRow dualCol) i (permutation j i)).re = score m x (flipIndex j)
      rw [BlockGapRelabel.prod_submatrix, ← flip_correct j]
      exact h (flipIndex j)
    rw [← funext he]
    exact PairedMatchingReference.nonneg_of_rank_two B hB

private theorem rotated_axes : ∀ i, ContactOrbitData.axis 11 (axes i) = axes (rotate i) := by
  decide +kernel

theorem rotate_scores (A : Mat) (m : ℝ) (x : Fin 6 → ℝ) (h : ∀ p, (products A p).re = score m x p) :
    ∀ p, (products (BudgetSymmetry.stabilizerMatrix 11 A) p).re = score m (x ∘ rotate) p := by
  let r := Equiv.ofBijective rotate ⟨PrincipalTriangleCertificate.rotate_injective,
    Finite.surjective_of_injective PrincipalTriangleCertificate.rotate_injective⟩
  intro p
  have he := BudgetSymmetry.gap_stabilizer 11 A m p
  change m-(products (BudgetSymmetry.stabilizerMatrix 11 A) p).re =
    m-(products A (ContactOrbitData.vertex 11 p)).re at he
  rw [h] at he
  have hg : gap x (ContactOrbitData.vertex 11 p) = gap (x ∘ rotate) p := by
    unfold gap
    rw [ContactOrbitData.exceptional_vertex, ← Equiv.sum_comp r
      (fun i => x i * ordinary (axes i) (ContactOrbitData.vertex 11 p))]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change x (rotate i) * ordinary (axes (rotate i)) (ContactOrbitData.vertex 11 p) =
      x (rotate i) * ordinary (axes i) p
    rw [← rotated_axes,ContactOrbitData.ordinary_vertex]
  unfold score at he ⊢
  linarith only [he,hg]

end OMA.MDO4.PairedPrincipalSpectral
