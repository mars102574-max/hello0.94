import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1360
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3925868544
theorem step0 : Link 3925868544 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3925868544 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3925868544 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3925868544 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3925868544 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1872 (select marks 3) ⟨4316547267002367186340,4316549508565204460165,24289146015833,24289156963244,p1360,true⟩) 4318847974720975245976 4318850217565587613516 24289733202560 24289744154067 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1872 ⟨4316547267002367186340,4316549508565204460165,24289146015833,24289156963244,p1360,true⟩) 4318847974720975245976 4318850217565587613516 24289733202560 24289744154067 = true :=
  Parallel.done (i:=1872) mask leaf

end Psi094.Range32.Chunks.C1360
