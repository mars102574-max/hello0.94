import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1466
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4148166656
theorem step0 : Link 4148166656 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4148166656 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4148166656 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4148166656 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4148166656 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1978 (select marks 3) ⟨4560958520171820966301,4560960913234377972932,24349705601549,24349716983136,p1466,true⟩) 4563262548056479822368 4563264942276400247265 24350261329049 24350272714732 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1978 ⟨4560958520171820966301,4560960913234377972932,24349705601549,24349716983136,p1466,true⟩) 4563262548056479822368 4563264942276400247265 24350261329049 24350272714732 = true :=
  Parallel.done (i:=1978) mask leaf

end Psi094.Range32.Chunks.C1466
