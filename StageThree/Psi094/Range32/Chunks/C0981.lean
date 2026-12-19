import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0981
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3131047936
theorem step0 : Link 3131047936 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3131047936 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3131047936 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3131047936 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3131047936 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1493 (select marks 3) ⟨3442620154353430209147,3442621930641780802435,24040415547399,24040424942426,p0981,true⟩) 3444916854542558712892 3444918631866381557972 24041151743050 24041161142173 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1493 ⟨3442620154353430209147,3442621930641780802435,24040415547399,24040424942426,p0981,true⟩) 3444916854542558712892 3444918631866381557972 24041151743050 24041161142173 = true :=
  Parallel.done (i:=1493) mask leaf

end Psi094.Range32.Chunks.C0981
