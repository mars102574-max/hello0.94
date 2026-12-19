import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1048
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3271557120
theorem step0 : Link 3271557120 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3271557120 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3271557120 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3271557120 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3271557120 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1560 (select marks 3) ⟨3597090880663292797758,3597092732172780180851,24088682085603,24088691755062,p1048,true⟩) 3599398308949164054060 3599400161535958800891 24089386672606 24089396346161 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1560 ⟨3597090880663292797758,3597092732172780180851,24088682085603,24088691755062,p1048,true⟩) 3599398308949164054060 3599400161535958800891 24089386672606 24089396346161 = true :=
  Parallel.done (i:=1560) mask leaf

end Psi094.Range32.Chunks.C1048
