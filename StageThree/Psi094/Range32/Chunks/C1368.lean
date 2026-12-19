import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1368
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3942645760
theorem step0 : Link 3942645760 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3942645760 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3942645760 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3942645760 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3942645760 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1880 (select marks 3) ⟨4334995525783197504361,4334997778052235656574,24293834752627,24293845732806,p1368,true⟩) 4337300017905802691805 4337302271658426217829 24294419441341 24294430425616 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1880 ⟨4334995525783197504361,4334997778052235656574,24293834752627,24293845732806,p1368,true⟩) 4337300017905802691805 4337302271658426217829 24294419441341 24294430425616 = true :=
  Parallel.done (i:=1880) mask leaf

end Psi094.Range32.Chunks.C1368
