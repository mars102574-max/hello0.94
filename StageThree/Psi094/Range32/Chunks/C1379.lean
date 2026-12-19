import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1379
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3965714432
theorem step0 : Link 3965714432 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3965714432 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3965714432 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3965714432 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3965714432 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1891 (select marks 3) ⟨4360372694614297413577,4360374962108007295555,24300249291083,24300260316318,p1379,true⟩) 4362676928145512167548 4362679197558136477772 24300830579529 24300841608860 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1891 ⟨4360372694614297413577,4360374962108007295555,24300249291083,24300260316318,p1379,true⟩) 4362676928145512167548 4362679197558136477772 24300830579529 24300841608860 = true :=
  Parallel.done (i:=1891) mask leaf

end Psi094.Range32.Chunks.C1379
