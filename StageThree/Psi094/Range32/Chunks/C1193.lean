import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1193
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3575644160
theorem step0 : Link 3575644160 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3575644160 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3575644160 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3575644160 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3575644160 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1705 (select marks 3) ⟨3931466891722516605845,3931468916296662001968,24186405555858,24186415819237,p1193,true⟩) 3933772709116044633573 3933774734983570769566 24187050239297 24187060506772 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1705 ⟨3931466891722516605845,3931468916296662001968,24186405555858,24186415819237,p1193,true⟩) 3933772709116044633573 3933774734983570769566 24187050239297 24187060506772 = true :=
  Parallel.done (i:=1705) mask leaf

end Psi094.Range32.Chunks.C1193
