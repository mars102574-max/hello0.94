import StageOneIntegerRoot
import Lean.Elab.Command
import Lean.Util.CollectAxioms

run_cmd
  let env ← Lean.getEnv
  if env.allImportedModuleNames.any (fun n => (`Mathlib).isPrefixOf n) then
    throwError "Mathlib dependency"
  let some owner := env.getModuleIdx? `StageOneIntegerRoot | throwError "missing root"
  for n in [``Hello094.StageOneResult.joined, ``Hello094.StageOneResult.integerEndpoints] do
    unless env.getModuleIdxFor? n == some owner do throwError "incorrect owner"
    let some (.thmInfo _) := env.find? n | throwError "missing theorem"
    let axioms ← Lean.collectAxioms n
    unless axioms.isEmpty do throwError "{n}: {axioms}"
