import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1204
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3598712832
theorem step0 : Link 3598712832 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3598712832 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3598712832 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3598712832 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3598712832 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1716 (select marks 3) ⟨3956822967193076616392,3956825004773471982131,24193476368413,24193486676848,p1204,true⟩) 3959126760873399078244 3959128799626241799647 24194116920452 24194127232983 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1716 ⟨3956822967193076616392,3956825004773471982131,24193476368413,24193486676848,p1204,true⟩) 3959126760873399078244 3959128799626241799647 24194116920452 24194127232983 = true :=
  Parallel.done (i:=1716) mask leaf

end Psi094.Range32.Chunks.C1204
