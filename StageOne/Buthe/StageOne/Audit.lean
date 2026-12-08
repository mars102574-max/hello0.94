import Buthe.StageOne.LowBound
import Lean.Util.CollectAxioms
import Lean.Elab.Command
#check Buthe.StageOne.psi_bound_11_10000000
#print axioms Buthe.StageOne.psi_bound_11_10000000
#print axioms Buthe.StageOne.prefix_encloses_psi
#print axioms Buthe.StageOne.primePowerBase_iff
#print axioms Hello094.StageOneResult.integerEndpoints
run_cmd do
  let env ← Lean.getEnv
  for n in env.allImportedModuleNames do
    if (`Mathlib).isPrefixOf n || (`Batteries).isPrefixOf n then
      throwError m!"unexpected import {n}"
  for n in [``Buthe.StageOne.psi_bound_11_10000000,``Buthe.StageOne.prefix_encloses_psi,``Buthe.StageOne.primePowerBase_iff] do
    for ax in (← Lean.collectAxioms n) do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError m!"unexpected axiom {ax} for {n}"
