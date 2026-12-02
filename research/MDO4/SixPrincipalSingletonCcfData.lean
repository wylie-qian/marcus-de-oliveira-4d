import MDO4.LaurentSection
import MDO4.SixSectionData

/-! Factored principal and shifted-CCF charts for six-axis section 2. -/

namespace OMA.MDO4.SixPrincipalSingletonCcfData

set_option Elab.async false

open SectionExpression (Expr)
open FiveChamberCertificate (constant coordinate)

local instance : Add (Expr 6) := ⟨Expr.add⟩
local instance : Mul (Expr 6) := ⟨Expr.mul⟩

@[simp] private theorem add_value (a b : Expr 6) (z : Fin 6 → ℝ) :
    (a+b).value z = a.value z+b.value z := rfl

@[simp] private theorem mul_value (a b : Expr 6) (z : Fin 6 → ℝ) :
    (a*b).value z = a.value z*b.value z := rfl

structure Principal where
  first : Expr 6
  second : Expr 6
  third : Expr 6
  denominator : Expr 6
  slack : Expr 6

/-- Three simplex charts and the chart with large second coefficient. -/
def principal (p : Fin 4) : Principal :=
  let a : Expr 6 := coordinate 0
  let b : Expr 6 := coordinate 1
  let c : Expr 6 := coordinate 2
  let one := constant 1
  let two := constant 2
  let S := a+b+c
  let V := one+S
  match p.val with
  | 0 => ⟨S,c,b,V,one+S*(two+a)⟩
  | 1 =>
    let L := one+a+b
    ⟨c,S,b,V,L*L+c*(two+a)⟩
  | 2 =>
    let L := one+a
    ⟨b+c,a+c,a+b,V,L*L+two*(b+c)⟩
  | _ =>
    let W := one+a+c
    let B := one+b
    let K := one+c
    let V := B*W
    ⟨a,B*V,c,V,K*K+a+b*(two+b)*W*K⟩

/-- Represent a product of named factors by their multiplicities. -/
def chartOf (factors : Fin 14 → Expr 6) (top bottom : Fin 6 → List (Fin 14)) :
    LaurentSection.Chart 6 6 14 :=
  ⟨factors,fun i j => (top i).count j,fun i j => (bottom i).count j⟩

/-- The three last-coordinate charts cover `D*L ≤ 1`, the high-product part
with `E < 1`, and the part with `E ≥ 1`, where `L = E+a`. -/
def chart (p : Fin 4) (q : Fin 3) : LaurentSection.Chart 6 6 14 :=
  let C := principal p
  let V := C.denominator
  let A := C.first
  let B := C.second
  let C₀ := C.third
  let U := C.slack
  let one := constant 1
  let x : Expr 6 := coordinate 3
  let y : Expr 6 := coordinate 4
  let z : Expr 6 := coordinate 5
  let X := one+x
  let Y := one+y
  let Z := one+z
  let L := A*Y+V*y
  let T := L+X*V*Y
  let R := V*Y+L
  match q.val with
  | 0 => chartOf ![V,A,B,C₀,U,y,Y,x,X,z,Z,L,T,R]
      ![[1],[2],[3],[4,6],[4,5],[4,9]] ![[0],[0],[0],[0,11,8],[0,0,6],[0,0]]
  | 1 => chartOf ![V,A,B,C₀,U,y,Y,x,X,z,Z,L,T,R]
      ![[1],[2],[3],[4,6,8],[4,5],[4,9,12,13]]
      ![[0],[0],[0],[0,11],[0,0,6],[0,0,0,11,6,7,10]]
  | _ =>
    let D := Y+x
    let L := V*Y+A
    let K := V*(x+y+y*D)+A*D
    chartOf ![V,A,B,C₀,U,Y,D,L,K,z,Z,one+D,V+L,one]
      ![[1],[2],[3],[4,6],[4,5],[4,11,12,9]] ![[0],[0],[0],[0,0],[0,0],[0,0,8,10]]

/-- The maximal net denominator exponents over all monomials of the original section. -/
def clearing : Fin 3 → Fin 14 → ℕ := ![
  ![12,0,0,0,0,0,3,0,3,0,0,3,0,0],
  ![14,0,0,0,0,0,4,2,0,0,2,4,0,0],
  ![14,0,0,0,0,0,0,0,2,0,2,0,0,0]]

def numerator (p : Fin 4) (q : Fin 3) : Expr 6 :=
  LaurentSection.cleared (chart p q) (clearing q) (SixSectionData.terms 2)

/-- A uniform bound per chart type on the bit length of the absolute coefficient sum. -/
def width (p : Fin 4) (q : Fin 3) : ℕ :=
  if p = 3 then (![52,64,59] : Fin 3 → ℕ) q else (![45,55,50] : Fin 3 → ℕ) q

/-- Individual degree limits for the mixed-radix packing of the cleared numerator. -/
def degree (p : Fin 4) (q : Fin 3) : Fin 6 → ℕ :=
  if p = 3 then ![![15,16,15,3,6,2],![18,19,18,5,8,2],![16,17,16,5,10,2]] q
  else ![![15,15,15,3,6,2],![18,18,18,5,8,2],![16,16,16,5,10,2]] q

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem powers_checked (t : SectionPolynomial.Term 6) (ht : t ∈ SixSectionData.terms 2) :
    let a := t.powers 0; let b := t.powers 1; let c := t.powers 2
    let d := t.powers 3; let e := t.powers 4; let f := t.powers 5
    d ≤ 3 ∧ e ≤ 3 ∧ f ≤ 2 ∧ e+f ≤ 4+d ∧ d+f ≤ 4 ∧
    a+b+c+d+2*e+2*f ≤ 12 ∧ a+b+c+d+2*e+3*f ≤ 14 ∧ a+b+c+2*d+2*e+2*f ≤ 14 := by
  have h : (SixSectionData.terms 2).all (fun t => decide
      (t.powers 3 ≤ 3 ∧ t.powers 4 ≤ 3 ∧ t.powers 5 ≤ 2 ∧ t.powers 4+t.powers 5 ≤ 4+t.powers 3 ∧
        t.powers 3+t.powers 5 ≤ 4 ∧
        t.powers 0+t.powers 1+t.powers 2+t.powers 3+2*t.powers 4+2*t.powers 5 ≤ 12 ∧
        t.powers 0+t.powers 1+t.powers 2+t.powers 3+2*t.powers 4+3*t.powers 5 ≤ 14 ∧
        t.powers 0+t.powers 1+t.powers 2+2*t.powers 3+2*t.powers 4+2*t.powers 5 ≤ 14)) = true := by
    decide +kernel
  exact (List.all_eq_true.mp h t ht |> decide_eq_true_eq.mp)

private theorem sum_six (g : Fin 6 → ℕ) : (∑ i, g i) = g 0+(g 1+g 2+g 3+g 4+g 5) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_five]
  rfl

private theorem vector_six {T : Type*} (a b c d e f : T) :
    let v : Fin 6 → T := ![a,b,c,d,e,f]
    v 0 = a ∧ v 1 = b ∧ v 2 = c ∧ v 3 = d ∧ v 4 = e ∧ v 5 = f :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem crossed_degree_le_two (t : SectionPolynomial.Term 6) (ht : t ∈ SixSectionData.terms 2) :
    t.powers 5 ≤ 2 := (powers_checked t ht).2.2.1

theorem singleton_degree_le_three (t : SectionPolynomial.Term 6) (ht : t ∈ SixSectionData.terms 2) :
    t.powers 3 ≤ 3 := (powers_checked t ht).1

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem term_bound (p : Fin 4) (q : Fin 3) (t : SectionPolynomial.Term 6) (ht : t ∈ SixSectionData.terms 2) :
    LaurentSection.termBound (chart p q) (clearing q) t := by
  have bounds := powers_checked t ht
  dsimp only at bounds
  change ∀ j, (∑ i, (chart p q).denominator i j*t.powers i) ≤
    clearing q j+(∑ i, (chart p q).numerator i j*t.powers i)
  intro j
  simp only [sum_six]
  fin_cases q <;> fin_cases j <;>
    norm_num [chart,chartOf,clearing,vector_six,List.count_cons,Fin.ext_iff] <;> omega

end OMA.MDO4.SixPrincipalSingletonCcfData
