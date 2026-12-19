import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1403
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4016046080
theorem step0 : Link 4016046080 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4016046080 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4016046080 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4016046080 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4016046080 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1915 (select marks 3) ⟨4415686793364678078093,4415689094538328443771,24314116090183,24314127213722,p1403,true⟩) 4417990497768683107103 4417992800258832390365 24314690095431 24314701223066 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1915 ⟨4415686793364678078093,4415689094538328443771,24314116090183,24314127213722,p1403,true⟩) 4417990497768683107103 4417992800258832390365 24314690095431 24314701223066 = true :=
  Parallel.done (i:=1915) mask leaf

end Psi094.Range32.Chunks.C1403
