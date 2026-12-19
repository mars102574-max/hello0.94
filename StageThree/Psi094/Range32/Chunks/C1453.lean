import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1453
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4120903680
theorem step0 : Link 4120903680 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4120903680 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4120903680 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4120903680 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4120903680 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1965 (select marks 3) ⟨4530980726735383239399,4530983101372285940717,24342455466683,24342466795022,p1453,true⟩) 4533285326463047341702 4533287702224350971917 24343014869832 24343026202267 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1965 ⟨4530980726735383239399,4530983101372285940717,24342455466683,24342466795022,p1453,true⟩) 4533285326463047341702 4533287702224350971917 24343014869832 24343026202267 = true :=
  Parallel.done (i:=1965) mask leaf

end Psi094.Range32.Chunks.C1453
