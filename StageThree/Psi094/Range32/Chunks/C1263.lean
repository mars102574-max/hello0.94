import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1263
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3722444800
theorem step0 : Link 3722444800 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3722444800 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3722444800 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3722444800 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3722444800 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1775 (select marks 3) ⟨4092897221329913606272,4092899333864377344859,24230644582621,24230655132720,p1263,true⟩) 4095200821667910059531 4095202935415081102458 24231263848979 24231274403174 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1775 ⟨4092897221329913606272,4092899333864377344859,24230644582621,24230655132720,p1263,true⟩) 4095200821667910059531 4095202935415081102458 24231263848979 24231274403174 = true :=
  Parallel.done (i:=1775) mask leaf

end Psi094.Range32.Chunks.C1263
