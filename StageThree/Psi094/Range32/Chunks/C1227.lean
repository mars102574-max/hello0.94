import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1227
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3646947328
theorem step0 : Link 3646947328 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3646947328 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3646947328 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3646947328 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3646947328 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1739 (select marks 3) ⟨4009880271464048380927,4009882337958106371524,24208115469118,24208125871761,p1227,true⟩) 4012182021188772136202 4012184088869729900063 24208747551622 24208757958361 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1739 ⟨4009880271464048380927,4009882337958106371524,24208115469118,24208125871761,p1227,true⟩) 4012182021188772136202 4012184088869729900063 24208747551622 24208757958361 = true :=
  Parallel.done (i:=1739) mask leaf

end Psi094.Range32.Chunks.C1227
