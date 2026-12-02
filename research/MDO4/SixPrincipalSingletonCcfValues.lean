import MDO4.SixPrincipalSingletonCcfData

/-! The evaluated denominator, numerator and clearing product of each chart. -/

namespace OMA.MDO4.SixPrincipalSingletonCcfData

open scoped BigOperators
open SectionExpression (Expr)

set_option Elab.async false

private theorem product_count (s : List (Fin 14)) (g : Fin 14 → ℝ) :
    (∏ i, g i^s.count i) = (s.map g).prod := by
  rw [Finset.prod_list_map_count]
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  rw [List.count_eq_zero_of_not_mem (fun hm => hi (List.mem_toFinset.mpr hm)),pow_zero]

@[simp] private theorem chartOf_denominator (f : Fin 14 → Expr 6) (top bot : Fin 6 → List (Fin 14))
    (z : Fin 6 → ℝ) (i : Fin 6) :
    LaurentSection.scalarProduct (chartOf f top bot) z ((chartOf f top bot).denominator i) =
      ((bot i).map (fun j => (f j).value z)).prod := by
  exact product_count (bot i) (fun j => (f j).value z)

@[simp] private theorem chartOf_numerator (f : Fin 14 → Expr 6) (top bot : Fin 6 → List (Fin 14))
    (z : Fin 6 → ℝ) (i : Fin 6) :
    LaurentSection.scalarProduct (chartOf f top bot) z ((chartOf f top bot).numerator i) =
      ((top i).map (fun j => (f j).value z)).prod := by
  exact product_count (top i) (fun j => (f j).value z)

theorem slack_value (p : Fin 4) (z : Fin 6 → ℝ) :
    let P := principal p
    P.slack.value z = (P.denominator.value z)^2-P.first.value z*(P.second.value z+P.third.value z) := by
  fin_cases p <;> simp [principal] <;> ring

theorem denominator_value (p : Fin 4) (q : Fin 3) (z : Fin 6 → ℝ) (i : Fin 6) :
    LaurentSection.scalarProduct (chart p q) z ((chart p q).denominator i) =
      let P := principal p
      let V := P.denominator.value z
      let A := P.first.value z
      let x := z 3; let y := z 4; let t := z 5
      let L := A*(1+y)+V*y
      match q.val with
      | 0 => (![V,V,V,V*L*(1+x),V^2*(1+y),V^2] : Fin 6 → ℝ) i
      | 1 => (![V,V,V,V*L,V^2*(1+y),V^3*L*(1+y)*x*(1+t)] : Fin 6 → ℝ) i
      | _ =>
        let D := 1+y+x
        let K := V*(x+y+y*D)+A*D
        (![V,V,V,V^2,V^2,V^2*K*(1+t)] : Fin 6 → ℝ) i := by
  generalize hP : principal p = P
  fin_cases q <;> fin_cases i <;> simp [chart,hP] <;> ring

theorem numerator_value (p : Fin 4) (q : Fin 3) (z : Fin 6 → ℝ) (i : Fin 6) :
    LaurentSection.scalarProduct (chart p q) z ((chart p q).numerator i) =
      let P := principal p
      let V := P.denominator.value z
      let A := P.first.value z
      let B := P.second.value z
      let C := P.third.value z
      let U := P.slack.value z
      let x := z 3; let y := z 4; let t := z 5
      let L := A*(1+y)+V*y
      match q.val with
      | 0 => (![A,B,C,U*(1+y),U*y,U*t] : Fin 6 → ℝ) i
      | 1 => (![A,B,C,U*(1+x)*(1+y),U*y,U*(L+(1+x)*V*(1+y))*(V*(1+y)+L)*t] : Fin 6 → ℝ) i
      | _ =>
        let D := 1+y+x
        let L := V*(1+y)+A
        (![A,B,C,U*D,U*(1+y),U*(1+D)*(V+L)*t] : Fin 6 → ℝ) i := by
  generalize hP : principal p = P
  fin_cases q <;> fin_cases i <;> simp [chart,hP] <;> ring

theorem clearing_value (p : Fin 4) (q : Fin 3) (z : Fin 6 → ℝ) :
    LaurentSection.scalarProduct (chart p q) z (clearing q) =
      let P := principal p
      let V := P.denominator.value z
      let A := P.first.value z
      let x := z 3; let y := z 4; let t := z 5
      let L := A*(1+y)+V*y
      match q.val with
      | 0 => V^12*(1+y)^3*(1+x)^3*L^3
      | 1 => V^14*(1+y)^4*x^2*(1+t)^2*L^4
      | _ =>
        let D := 1+y+x
        let K := V*(x+y+y*D)+A*D
        V^14*K^2*(1+t)^2 := by
  generalize hP : principal p = P
  fin_cases q <;> simp [LaurentSection.scalarProduct,chart,clearing,chartOf,Fin.prod_univ_succ,hP] <;> ring

end OMA.MDO4.SixPrincipalSingletonCcfData
