import MDO4.FourDimensional
import Lean.Util.FoldConsts
import Lean.DeclarationRange

/-! Inspect the declarations used by the two original proofs in the current local build. -/
open Lean

run_cmd do
  let env ← getEnv
  for (root, label, includeChild) in [
      (``OMA.MDO4.FourDimensional.remaining_H2, "remaining", false),
      (``OMA.MDO4.FourDimensional.four_dimensional, "parent", true)] do
    let mut visited : Std.HashSet Name := {}
    let mut modules : Std.HashSet Name := {}
    let mut todo := [root]
    let mut lines := #[]
    while let u :: rest := todo do
      todo := rest
      if visited.contains u then continue
      visited := visited.insert u
      let some info := env.find? u | throwError "Unresolved constant {u} in {root}."
      let some idx := env.getModuleIdxFor? u | continue
      let mod := env.header.moduleNames[idx.toNat]!
      let child := `OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1
      unless Name.isPrefixOf `MDO4 mod || (includeChild && mod == child) do continue
      modules := modules.insert mod
      let mut span := ""
      if let some r ← findDeclarationRanges? u then
        span := s!"{r.range.pos.line}-{r.range.endPos.line}"
      lines := lines.push s!"{mod}\t{u}\t{span}"
      todo := info.getUsedConstantsAsSet.toList ++ todo
    if let some output ← IO.getEnv "MDO4_INVENTORY_DIR" then
      let directory : System.FilePath := output
      IO.FS.createDirAll directory
      IO.FS.writeFile (directory / (label ++ ".tsv")) (String.intercalate "\n" lines.toList)
    logInfo m!"{root}: {lines.size} local constants in {modules.size} modules. All referenced constants resolve."
