import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1369
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3944742912
theorem step0 : Link 3944742912 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3944742912 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3944742912 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3944742912 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3944742912 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1881 (select marks 3) ⟨4337300017905802691805,4337302271658426217829,24294419441341,24294430425616,p1369,true⟩) 4339606181214017363033 4339608436258114183346 24295003819293 24295014807664 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1881 ⟨4337300017905802691805,4337302271658426217829,24294419441341,24294430425616,p1369,true⟩) 4339606181214017363033 4339608436258114183346 24295003819293 24295014807664 = true :=
  Parallel.done (i:=1881) mask leaf

end Psi094.Range32.Chunks.C1369
