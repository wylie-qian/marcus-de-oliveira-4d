import MDO4.Paired96Simplex
import MDO4.Paired96Polynomial
import MDO4.LaurentSection

/-! Small common factors in the four normalized CCF charts. -/
namespace OMA.MDO4.Paired96ChartData

open Matrix SectionExpression
open LaurentSection (Chart)
open FiveChamberCertificate (constant coordinate)
open Paired96Simplex (vertices threshold first second)
open Paired96Polynomial (degrees)

def lambda : Fin 4 → Expr 6 := Fin.cons (constant 1) (coordinate ∘ Fin.castAdd 3)

def linear (v : Fin 4 → ℤ) : Expr 6 :=
  .add (.add (.mul (constant (v 0)) (lambda 0)) (.mul (constant (v 1)) (lambda 1)))
    (.add (.mul (constant (v 2)) (lambda 2)) (.mul (constant (v 3)) (lambda 3)))

def total : Expr 6 := linear (fun _ => 2)

def bound (c : Fin 4) (i : Fin 3) (j : Fin 4) : ℤ := vertices c j (first i) + vertices c j (second i)

def up (c : Fin 4) : Fin 6 → Expr 6 :=
  Fin.addCases (m := 3) (n := 3) (fun i => linear (fun j => vertices c j i)) (fun i =>
    let t := coordinate (Fin.natAdd 3 i)
    if threshold i ≤ c then .mul total t else t)

def down (c : Fin 4) : Fin 6 → Expr 6 :=
  Fin.addCases (m := 3) (n := 3) (fun i => linear (fun j => 2-vertices c j i)) (fun i =>
    if threshold i ≤ c then
      .add (linear (bound c i)) (.mul (linear (fun j => bound c i j-2)) (coordinate (Fin.natAdd 3 i)))
    else constant 1)

def chart (c : Fin 4) : Chart 6 6 12 where
  factor i := Fin.addCases (m := 6) (n := 6) (up c) (down c) i
  numerator i j := if j = Fin.castAdd 6 i then 1 else 0
  denominator i j := if j = Fin.natAdd 6 i then 1 else 0

def clearing : Fin 12 → ℕ := Fin.addCases (m := 6) (n := 6) (fun _ => 0) degrees

def box (c : Fin 4) : Fin 6 → ℕ := Fin.addCases (m := 3) (n := 3) (fun _ => 9+2*c.val) (fun _ => 2)
def bits (c : Fin 4) : ℕ := (![36,43,50,59] : Fin 4 → ℕ) c

end OMA.MDO4.Paired96ChartData
