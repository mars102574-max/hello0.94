import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1264
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3724541952
theorem step0 : Link 3724541952 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3724541952 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3724541952 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3724541952 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3724541952 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1776 (select marks 3) ⟨4095200821667910059531,4095202935415081102458,24231263848979,24231274403174,p1264,true⟩) 4097509557345841508124 4097511672460883683223 24231882766754 24231893325045 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1776 ⟨4095200821667910059531,4095202935415081102458,24231263848979,24231274403174,p1264,true⟩) 4097509557345841508124 4097511672460883683223 24231882766754 24231893325045 = true :=
  Parallel.done (i:=1776) mask leaf

end Psi094.Range32.Chunks.C1264
