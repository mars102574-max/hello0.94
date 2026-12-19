import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1155
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3495952384
theorem step0 : Link 3495952384 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3495952384 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3495952384 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3495952384 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3495952384 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1667 (select marks 3) ⟨3843830430381646131393,3843832407829618578975,24161623195995,24161633303726,p1155,true⟩) 3846137353166768766808 3846139331756811955169 24162282570936 24162292682763 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1667 ⟨3843830430381646131393,3843832407829618578975,24161623195995,24161633303726,p1155,true⟩) 3846137353166768766808 3846139331756811955169 24162282570936 24162292682763 = true :=
  Parallel.done (i:=1667) mask leaf

end Psi094.Range32.Chunks.C1155
