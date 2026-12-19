import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1017
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3206545408
theorem step0 : Link 3206545408 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3206545408 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3206545408 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3206545408 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3206545408 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1529 (select marks 3) ⟨3525630975168542845695,3525632791062318562191,24066612876771,24066622419254,p1017,true⟩) 3527941067497980035038 3527942884529892764040 24067331744442 24067341291021 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1529 ⟨3525630975168542845695,3525632791062318562191,24066612876771,24066622419254,p1017,true⟩) 3527941067497980035038 3527942884529892764040 24067331744442 24067341291021 = true :=
  Parallel.done (i:=1529) mask leaf

end Psi094.Range32.Chunks.C1017
