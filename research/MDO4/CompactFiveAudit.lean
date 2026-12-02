import MDO4.CompactFiveSigns
import MDO4.CompactChamberSigns
import MDO4.FiveCompleteSigns
import Lean.DeclarationRange
import Lean.Util.FoldConsts

/-! Audit the new five-axis interface and its marginal declaration dependencies. -/

open Lean Elab Command
open OMA.MDO4

private theorem signCases_agree : CompactFiveSigns.signCases = FiveSignCases.cases := by decide +kernel
private theorem orderCases_agree : CompactFiveSigns.orderCases = FiveChamberOrder.cases := rfl

example : ∀ j, SectionFactorBudget.PositiveOnBudget (FiveSectionData.axes j) (FiveSectionData.terms j) :=
  CompactFiveSigns.evaluate_pos

example (j : Fin 73) (h : j ∈ FiveSignCases.cases) : CompactFiveBase.Sign j :=
  CompactFiveSigns.evaluate_sign_case j (signCases_agree.symm ▸ h)

example (j : Fin 73) (h : j ∈ FiveChamberOrder.cases) : CompactFiveBase.Sign j :=
  CompactFiveSigns.evaluate_order_case j (orderCases_agree.symm ▸ h)

private def owner (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n |>.bind (env.header.modules[·]?)).map (·.module)

private def originalDispatch : List Name :=
  [``FiveCompleteSigns.evaluate_pos, ``FiveSignCases.evaluate_pos, ``FiveChamberOrder.evaluate_pos]

private partial def declarations (env : Environment) (cut : List Name) (todo : List Name)
    (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n || cut.contains n then declarations env cut rest seen
    else if (owner env n).any (fun m => (`MDO4).isPrefixOf m) then
      let deps := (env.find? n).map (fun c => c.getUsedConstantsAsSet.toList) |>.getD []
      declarations env cut (deps ++ rest) (seen.insert n)
    else declarations env cut rest seen

private def forbidden (m : Name) : Bool :=
  let n := m.toString
  n.startsWith "MDO4.FiveSubface" ||
    ["MDO4.FiveCompleteSigns", "MDO4.FiveSignCases", "MDO4.FiveChamberStraight",
      "MDO4.FiveChamberOrder", "MDO4.FiveChamberFractional"].contains n

private def writeSpans (env : Environment) (root : System.FilePath) (name : String) (seen : Array Name) :
    CommandElabM Unit := do
  let mut records := #[]
  for c in seen do
    if let some m := owner env c then
      if let some r ← findDeclarationRanges? c then
        records := records.push s!"{m}\t{c}\t{r.range.pos.line}-{r.range.endPos.line}"
  IO.FS.writeFile (root / (name ++ ".tsv")) (String.intercalate "\n" records.toList)

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let footprint := declarations env [] [``CompactFiveSigns.evaluate_pos]
  let invalid := footprint.toArray.filter (fun decl => (owner env decl).any forbidden)
  unless invalid.isEmpty do
    throwError "An expanded five-axis proof is still reachable: {invalid}"
  unless footprint.contains ``CompactFiveProjection.positive_face &&
      footprint.contains ``CompactFiveFractional.evaluate_pos do
    throwError "The signs must use both the six-axis faces and the independent fractional seed"
  let common := declarations env originalDispatch [``CompactChamberSigns.evaluate_pos]
  let old := declarations env [] originalDispatch
  let oldExtra := old.toArray.filter (fun c => !common.contains c)
  let newExtra := footprint.toArray.filter (fun c => !common.contains c)
  if let some path ← IO.getEnv "MDO4_COMPACT_FIVE_INVENTORY" then
    let output : System.FilePath := path
    IO.FS.createDirAll output
    writeSpans env output "common" common.toArray
    writeSpans env output "expanded" oldExtra
    writeSpans env output "compact" newExtra
  logInfo m!"The 73 signs use no expanded five-axis batch. Relative declaration counts {oldExtra.size} → {newExtra.size}."

#print axioms OMA.MDO4.CompactFiveProjection.positive_face
#print axioms OMA.MDO4.CompactFiveSigns.evaluate_pos
