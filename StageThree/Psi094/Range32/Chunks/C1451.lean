import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1451
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4116709376
theorem step0 : Link 4116709376 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4116709376 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4116709376 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4116709376 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4116709376 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1963 (select marks 3) ⟨4526360939464486488277,4526363311151864589823,24341335805820,24341347125967,p1451,true⟩) 4528666954494872651224 4528669327538524228920 24341895778773 24341907103016 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1963 ⟨4526360939464486488277,4526363311151864589823,24341335805820,24341347125967,p1451,true⟩) 4528666954494872651224 4528669327538524228920 24341895778773 24341907103016 = true :=
  Parallel.done (i:=1963) mask leaf

end Psi094.Range32.Chunks.C1451
