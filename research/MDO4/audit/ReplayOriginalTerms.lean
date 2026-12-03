import Lean.Replay
import Lean.Util.FoldConsts

/-! Replay selected proof terms in order, with only the official parent reduction and Mathlib initially imported. -/
open Lean

private def checkedData (m : Name) : IO (Array (ModuleData × CompactedRegion)) := do
  let p ← findOLean m
  let mut paths := #[p]
  let server := OLeanLevel.server.adjustFileName p
  if ← server.pathExists then
    paths := paths.push server
    let priv := OLeanLevel.private.adjustFileName p
    if ← priv.pathExists then paths := paths.push priv
  readModuleDataParts paths

private def replayModule (env : Environment) (m : Name) (wanted : Std.HashSet String) :
    IO (Environment × Array CompactedRegion) := do
  let parts ← checkedData m
  let some (data, _) := parts.back? | throw <| IO.userError s!"Empty module {m}"
  let mut chosen : Std.HashMap Name ConstantInfo := {}
  for n in data.constNames, ci in data.constants do
    if wanted.contains n.toString then
      if env.contains n || ci.isUnsafe || ci.isPartial || ci.isAxiom then
        throw <| IO.userError s!"Unexpected declaration {n} in {m}"
      chosen := chosen.insert n ci
  unless chosen.size == wanted.size do
    let missing := wanted.toArray.filter fun s => !(chosen.toList.any fun p => p.1.toString == s)
    throw <| IO.userError s!"Missing declarations in {m}: {missing}"
  let allDecls : Std.HashMap Name ConstantInfo := .ofList (data.constNames.zip data.constants).toList
  let mut pending := chosen.toList.map Prod.snd
  while let ci :: rest := pending do
    pending := rest
    let mut used := ci.getUsedConstantsAsSet.toList
    if let .inductInfo ind := ci then used := ind.all ++ ind.ctors ++ used
    for dep in used do
      if chosen.contains dep || env.contains dep then continue
      if let some record := allDecls[dep]? then
        if record.isUnsafe || record.isPartial || record.isAxiom then
          throw <| IO.userError s!"Unexpected internal dependency {dep} in {m}"
        chosen := chosen.insert dep record
        pending := record :: pending
  let start ← IO.monoMsNow
  let updated ← env.replay chosen
  IO.println s!"{m} {chosen.size} declarations including {chosen.size-wanted.size} companion declarations checked in {(← IO.monoMsNow)-start} ms"
  (← IO.getStdout).flush
  return (updated,parts.map Prod.snd)

unsafe def main (args : List String) : IO Unit := do
  let [manifest] := args | throw <| IO.userError "Expected an ordered manifest file"
  initSearchPath (← findSysroot)
  let text ← IO.FS.readFile manifest
  let targets := text.splitOn "\n\n"
  let official := `OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1
  withImportModules #[{module := official, importAll := true}, {module := `Mathlib, importAll := true}] {} fun base => do
    let mut current := base
    let mut regions := #[]
    let mut count := 0
    for block in targets do
      let lines := (block.trimAscii.toString.splitOn "\n").map (·.trimAscii.toString)
      let mod :: decls := lines | throw <| IO.userError "Empty manifest group"
      let wanted : Std.HashSet String := .ofList decls
      let (next,more) ← replayModule current mod.toName wanted
      current := next
      regions := regions ++ more
      count := count + wanted.size
    IO.println s!"Replayed {count} declarations from {targets.length} modules in a fresh project-proof environment ({regions.size} serialized regions)."
