import MDO4.FourDimensional
import Lean.Util.FoldConsts
import Lean.DeclarationRange

/-! Inspect the declarations used by the two original proofs in the current local build. -/
open Lean

run_cmd do
  let env ← getEnv
  let fullDir ← IO.getEnv "MDO4_INVENTORY_DIR"
  let mut requests := [
      ([``OMA.MDO4.FourDimensional.remaining_H2], "remaining", false, fullDir),
      ([``OMA.MDO4.FourDimensional.four_dimensional], "parent", true, fullDir)]
  if let some directory ← IO.getEnv "MDO4_CONDITIONAL_INVENTORY_DIR" then
    let core := [``OMA.MDO4.SevenContactTarget.remaining_H2_of_canonical_budget_support,
      ``OMA.MDO4.CurveContactGrowth.grow_below_seven]
    requests := requests ++ [(core, "conditional-remaining", false, some directory),
      (core ++ [``OMA.MDO4.four_of_remaining_H2], "conditional-parent", true, some directory)]
  for (roots, label, includeChild, output) in requests do
    let root := roots.head!
    let mut visited : Std.HashSet Name := {}
    let mut modules : Std.HashSet Name := {}
    let mut todo := roots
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
    if let some path := output then
      let directory : System.FilePath := path
      IO.FS.createDirAll directory
      IO.FS.writeFile (directory / (label ++ ".tsv")) (String.intercalate "\n" lines.toList)
    let subject := if roots.length = 1 then root.toString else label
    logInfo m!"{subject}: {lines.size} local constants in {modules.size} modules. All referenced constants resolve."
