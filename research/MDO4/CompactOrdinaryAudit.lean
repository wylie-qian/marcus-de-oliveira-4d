import MDO4.CompactOrdinarySigns
import Lean.DeclarationRange
import Lean.Util.FoldConsts

/-! Audit the checked ordinary signs and export their two source stages. -/

open Lean Elab Command
open OMA.MDO4

private def owner (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n |>.bind (env.header.modules[·]?)).map (·.module)

private partial def declarations (env : Environment) (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then declarations env rest seen
    else if (owner env n).any (fun m => (`MDO4).isPrefixOf m) then
      let deps := (env.find? n).map (fun c => c.getUsedConstantsAsSet.toList) |>.getD []
      declarations env (deps ++ rest) (seen.insert n)
    else declarations env rest seen

private def sourcePrefix : Name := `OMA.MDO4.CompactOrdinarySigns.assembly

private def originalName (n : Name) : Name :=
  if sourcePrefix.isPrefixOf n then strip n else n
where
  strip (n : Name) : Name :=
    if n == sourcePrefix then .anonymous else
    match n with
    | .str p s => .str (strip p) s
    | .num p i => .num (strip p) i
    | .anonymous => .anonymous

private def forbidden (m : Name) : Bool :=
  let s := m.toString
  s.startsWith "MDO4.FiveSubface" ||
    ["MDO4.FiveCompleteSigns", "MDO4.FiveSignCases", "MDO4.FiveChamberStraight",
      "MDO4.FiveChamberOrder", "MDO4.FiveChamberFractional"].contains s

private def writeSpans (env : Environment) (root : System.FilePath) (name : String) (selected : Array Name)
    (rebase := true) :
    CommandElabM Unit := do
  let mut records := #[]
  for c in selected do
    let origin := if rebase then originalName c else c
    if let some m := owner env origin then
      let span ← findDeclarationRanges? origin
      let limits := span.map (fun r => s!"{r.range.pos.line}-{r.range.endPos.line}") |>.getD ""
      records := records.push s!"{m}\t{origin}\t{limits}"
  IO.FS.writeFile (root / (name ++ ".tsv")) (String.intercalate "\n" records.toList)

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let old := declarations env [``CompactChamberSigns.evaluate_pos]
  let whole := declarations env [``CompactOrdinarySigns.evaluate_pos]
  let forbidden := whole.toArray.filter (fun n => (owner env n).any forbidden)
  unless forbidden.isEmpty do
    throwError "An expanded five-axis proof is still reachable: {forbidden}"
  let early := declarations env [``CompactFiveSigns.evaluate_pos]
  unless whole.contains ``CompactFiveSigns.evaluate_pos &&
      early.toArray.all (fun n => whole.contains n) do
    throwError "The new entry does not use the checked five-axis dispatch"
  let late := whole.toArray.filter (fun c => !early.contains c &&
    !(c == ``CompactOrdinarySigns.evaluate_pos || c == ``CompactOrdinarySigns.cases))
  if let some path ← IO.getEnv "MDO4_COMPACT_ORDINARY_INVENTORY" then
    let output : System.FilePath := path
    IO.FS.createDirAll output
    writeSpans env output "old" old.toArray
    writeSpans env output "early" early.toArray
    writeSpans env output "late" late
    writeSpans env output "root" whole.toArray (rebase := false)
  logInfo m!"The compact ordinary signs use {whole.toArray.size} declarations, previously {old.toArray.size}."

example : CompactOrdinarySigns.cases = CompactChamberSigns.cases := rfl

#print axioms OMA.MDO4.CompactOrdinarySigns.evaluate_pos
