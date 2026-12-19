import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1448
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4110417920
theorem step0 : Link 4110417920 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4110417920 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4110417920 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4110417920 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4110417920 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1960 (select marks 3) ⟨4519441594102446362549,4519443961493478882704,24339654173736,24339665481595,p1448,true⟩) 4521741754295670044850 4521744123037702020138 24340215003597 24340226315552 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1960 ⟨4519441594102446362549,4519443961493478882704,24339654173736,24339665481595,p1448,true⟩) 4521741754295670044850 4521744123037702020138 24340215003597 24340226315552 = true :=
  Parallel.done (i:=1960) mask leaf

end Psi094.Range32.Chunks.C1448
