import MDO4.CompactSupportCoverCertified
import Lean.Util.FoldConsts

/-! Inspect the actual declaration graph of the compact support entry points. -/

open Lean Elab Command

private def owner (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n |>.bind (env.header.modules[·]?)).map (·.module)

private partial def declarationDependencies (env : Environment) (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then declarationDependencies env rest seen
    else if (owner env n).any (fun m => (`MDO4).isPrefixOf m) then
      let deps := (env.find? n).map (fun c => c.getUsedConstantsAsSet.toList) |>.getD []
      declarationDependencies env (deps ++ rest) (seen.insert n)
    else declarationDependencies env rest seen

private def forbiddenModule (mod : Name) : Bool :=
  let s := mod.toString
  s.startsWith "MDO4.EightMaximizers" ||
  s.startsWith "MDO4.FourSectionCertificate" || s.startsWith "MDO4.FiveSectionCertificate" ||
  s.startsWith "MDO4.FourKronecker" || s.startsWith "MDO4.FiveKronecker" ||
  s.startsWith "MDO4.FourSectionSquare" || s.startsWith "MDO4.FiveSectionSquare"

private def audit : CommandElabM Unit := do
  let env ← getEnv
  let entries :=
    [``OMA.MDO4.CompactSupportCoverCertified.lower_budget,
      ``OMA.MDO4.CompactSupportCoverCertified.remaining_H2_of_rows,
      ``OMA.MDO4.CompactSupportCoverCertified.four_of_rows]
  let seen := declarationDependencies env entries
  let deps := seen.toArray
  unless seen.contains ``OMA.MDO4.RectangleRemainderSigns.evaluate_pos &&
      seen.contains ``OMA.MDO4.SixKroneckerValue.square_of_mem &&
      seen.contains ``OMA.MDO4.NineMaximizers.evaluate_pos_table do
    throwError "The declaration traversal did not reach the expected six-axis and face signs"
  unless seen.contains ``OMA.MDO4.SixBudgetTable.row_of_residual do
    throwError "The forward cover did not use the 103 rows and three explicit five-cycle witnesses"
  if seen.contains ``OMA.MDO4.FiniteBudgetTarget.residual_counts then
    throwError "The forward cover still computes the four residual cardinalities"
  if seen.contains ``OMA.MDO4.SevenContactTarget.canonical_budget_support_of_remaining_H2 ||
      seen.contains ``OMA.MDO4.remaining_H2_iff_four then
    throwError "The positive implications still import a reverse implication"
  let allMods : NameSet := deps.foldl (fun acc c =>
    if let some m := owner env c then acc.insert m else acc) {}
  let bad := allMods.toArray.filter forbiddenModule
  let low := allMods.toArray.filter fun m =>
    let s := m.toString
    s.startsWith "MDO4.Four" || s.startsWith "MDO4.Five" || s.startsWith "MDO4.Nine"
  let lowDecls (m : Name) := (deps.filter (fun c => owner env c == some m)).toList
  logInfo m!"{deps.size} declarations in {allMods.toArray.size} proof modules"
  logInfo m!"Lower modules in proof: {low.toList}"
  logInfo m!"NineMaximizers declarations: {lowDecls `MDO4.NineMaximizers}"
  logInfo m!"Forbidden proof modules: {bad.toList}"
  if !bad.isEmpty then throwError "A four- or five-axis determinant proof is still used"

set_option maxHeartbeats 0 in
run_cmd audit

#print axioms OMA.MDO4.CompactSupportCover.lower_budget_of_selected
#print axioms OMA.MDO4.CompactSupportCoverCertified.lower_budget
#print axioms OMA.MDO4.CompactSupportCoverCertified.remaining_H2_of_rows
#print axioms OMA.MDO4.CompactSupportCoverCertified.four_of_rows
