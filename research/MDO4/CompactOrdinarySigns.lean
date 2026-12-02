import MDO4.CompactFiveSigns
import MDO4.CompactChamberSigns
import Lean.Util.FoldConsts

/-! Reuse the chamber proofs with the compact five-axis signs. -/

open Lean Elab Command
open OMA.MDO4

private def expandedFull : Name := ``FiveCompleteSigns.evaluate_pos
private def expandedSign : Name := ``FiveSignCases.evaluate_pos
private def expandedOrder : Name := ``FiveChamberOrder.evaluate_pos
private def compactFive : Name := ``CompactFiveSigns.evaluate_pos

private def isExpandedDispatch (n : Name) : Bool :=
  n == expandedFull || n == expandedSign || n == expandedOrder

private def owner (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n |>.bind (env.header.modules[·]?)).map (·.module)

private abbrev Substitutions := Std.HashMap Name Name

/-- Use the unrestricted compact sign and omit the membership proof of a restricted sign. -/
private def substitute (substitutions : Substitutions) (e : Expr) : Expr :=
  let withCompactSigns := e.replace fun term => do
    guard term.isApp
    let .const n _ := term.getAppFn | none
    guard (isExpandedDispatch n)
    let args := term.getAppArgs
    if n == expandedFull then some (mkAppN (mkConst compactFive) args)
    else if args.size ≥ 2 then
      some (mkAppN (mkConst compactFive) (#[args[0]!] ++ args.extract 2 args.size))
    else none
  withCompactSigns.replace fun term => do
    let .const n levels := term | none
    let n' ← substitutions[n]?
    if n == n' then none else some (.const n' levels)

private partial def assemble (env : Environment) (n : Name) : StateT Substitutions CommandElabM Unit := do
  if isExpandedDispatch n || (← get).contains n || !(owner env n).any (fun m => (`MDO4).isPrefixOf m) then return
  let some c := env.find? n | throwError "Unresolved proof dependency {n}"
  modify (·.insert n n)
  let used := c.getUsedConstantsAsSet.toList
  for dep in used do
    assemble env dep
  let substitutions ← get
  unless used.any (fun a => isExpandedDispatch a || (substitutions[a]?).any (· != a)) do return
  let .thmInfo thm := c | throwError "Expected a theorem in the sign substitution, found {n}"
  let name := `OMA.MDO4.CompactOrdinarySigns.assembly ++ n
  let value := substitute substitutions thm.value
  let type := substitute substitutions thm.type
  if (value.getUsedConstants ++ type.getUsedConstants).any isExpandedDispatch then
    throwError "Incomplete application of an expanded sign in {n}"
  -- Submit each changed declaration to the kernel in dependency order.
  liftM <| liftCoreM <| Lean.addDecl <| .thmDecl {thm with name, type, value}
  modify (·.insert n name)

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
set_option Elab.async false in
run_cmd do
  let (_, substitutions) ← (assemble (← getEnv) ``CompactChamberSigns.evaluate_pos).run {}
  logInfo m!"Checked {(substitutions.toArray.filter (fun (a,b) => a != b)).size} chamber declarations with compact five-axis signs."

namespace OMA.MDO4.CompactOrdinarySigns

def cases : Finset (Fin 103) := CompactChamberSigns.cases

/-- Strict budget signs for all ordinary six-axis rows, with five-axis face reuse. -/
theorem evaluate_pos (j : Fin 103) (h : j ∈ cases) :
    SectionFactorBudget.PositiveOnBudget (SixSectionData.axes j) (SixSectionData.terms j) :=
  assembly.OMA.MDO4.CompactChamberSigns.evaluate_pos j h

end OMA.MDO4.CompactOrdinarySigns
