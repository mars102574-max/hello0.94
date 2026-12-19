import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1279
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3755999232
theorem step0 : Link 3755999232 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3755999232 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3755999232 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3755999232 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3755999232 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1791 (select marks 3) ⟨4129792062756717957608,4129794195275016988847,24240511232028,24240521847663,p1279,true⟩) 4132097340137060095122 4132099474037819601662 24241124967653 24241135587384 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1791 ⟨4129792062756717957608,4129794195275016988847,24240511232028,24240521847663,p1279,true⟩) 4132097340137060095122 4132099474037819601662 24241124967653 24241135587384 = true :=
  Parallel.done (i:=1791) mask leaf

end Psi094.Range32.Chunks.C1279
