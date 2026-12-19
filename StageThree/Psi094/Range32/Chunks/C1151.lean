import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1151
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3487563776
theorem step0 : Link 3487563776 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3487563776 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3487563776 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3487563776 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3487563776 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1663 (select marks 3) ⟨3834608237619750411072,3834610209935832593936,24158981734814,24158991826161,p1151,true⟩) 3836911755397593391352 3836913728965649484070 24159642695274 24159652790717 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1663 ⟨3834608237619750411072,3834610209935832593936,24158981734814,24158991826161,p1151,true⟩) 3836911755397593391352 3836913728965649484070 24159642695274 24159652790717 = true :=
  Parallel.done (i:=1663) mask leaf

end Psi094.Range32.Chunks.C1151
