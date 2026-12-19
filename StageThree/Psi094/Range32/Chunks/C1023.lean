import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1023
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3219128320
theorem step0 : Link 3219128320 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3219128320 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3219128320 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3219128320 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3219128320 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1535 (select marks 3) ⟨3539467146065082449685,3539468968790472193617,24070919049597,24070928616656,p1023,true⟩) 3541766229894901556155 3541768053679860642494 24071635108281 24071644679436 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1535 ⟨3539467146065082449685,3539468968790472193617,24070919049597,24070928616656,p1023,true⟩) 3541766229894901556155 3541768053679860642494 24071635108281 24071644679436 = true :=
  Parallel.done (i:=1535) mask leaf

end Psi094.Range32.Chunks.C1023
