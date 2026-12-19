import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1258
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3711959040
theorem step0 : Link 3711959040 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3711959040 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3711959040 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3711959040 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3711959040 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1770 (select marks 3) ⟨4081348851607414044204,4081350957906007525561,24227543008301,24227553537920,p1258,true⟩) 4083655439980046339049 4083657547639381981199 24228164023513 24228174557228 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1770 ⟨4081348851607414044204,4081350957906007525561,24227543008301,24227553537920,p1258,true⟩) 4083655439980046339049 4083657547639381981199 24228164023513 24228174557228 = true :=
  Parallel.done (i:=1770) mask leaf

end Psi094.Range32.Chunks.C1258
