import MDO4.CompactChamberSigns
import MDO4.SixSignCases
import Lean.Util.FoldConsts

/-! Verify the compact dispatcher's original row set and its actual declaration dependencies. -/

open Lean Elab Command
open OMA.MDO4

example : CompactChamberSigns.cases = SixSignCases.cases := by decide +kernel

private def owner (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n |>.bind (env.header.modules[·]?)).map (·.module)

private partial def dependencies (env : Environment) (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then dependencies env rest seen
    else if (owner env n).any (fun m => (`MDO4).isPrefixOf m) then
      let deps := (env.find? n).map (fun c => c.getUsedConstantsAsSet.toList) |>.getD []
      dependencies env (deps ++ rest) (seen.insert n)
    else dependencies env rest seen

private def legacy (m : Name) : Bool :=
  let name := m.toString
  ["MDO4.SixFace", "MDO4.SixChamberStraight", "MDO4.SixChamberProjected", "MDO4.SixProjectedDFF"].any
    (fun tag : String => name.startsWith tag) ||
  ["MDO4.SixSignCases", "MDO4.SixChamberCrossed", "MDO4.SixChamberDisjoint",
    "MDO4.SixChamberExtra", "MDO4.SixDoubleCap", "MDO4.SixDoubleCapLow", "MDO4.SixTwoSingletonBernstein"].contains name

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let seen := dependencies env [``CompactChamberSigns.evaluate_pos]
  let modules : NameSet := seen.toArray.foldl (fun acc n =>
    if let some m := owner env n then acc.insert m else acc) {}
  let forbidden := modules.toArray.filter legacy
  unless forbidden.isEmpty do
    throwError "The compact dispatcher retains a superseded six-axis sign module: {forbidden}"
  if seen.contains ``SixTwoSingletonData.certificate || seen.contains ``SixTwoSingletonData.boundary then
    throwError "The two-singleton proof still uses a superseded table"
  unless seen.contains ``CompactChamberTable.expression_pos &&
      seen.contains ``CompactChamberOrdered.section_pos &&
      seen.contains ``CompactChamberDFFChart.positive_of_check &&
      seen.contains ``CompactChamberSingletonMiddle.middle_pos &&
      seen.contains ``SixSectionData.terms do
    throwError "The compact dispatcher does not reach all the expected shared checks"
  logInfo m!"The 88 rows match. {seen.toArray.size} declarations in {modules.toArray.size} proof modules. No superseded six-axis sign module is used."

#print axioms OMA.MDO4.CompactChamberSigns.evaluate_pos
