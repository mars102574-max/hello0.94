import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1515
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4250927104
theorem step0 : Link 4250927104 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4250927104 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4250927104 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4250927104 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4250927104 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2027 (select marks 3) ⟨4673932186466807046781,4673934652776557925138,24376611229573,24376622811864,p1515,true⟩) 4676235679735564599395 4676238147718081597485 24377153526356 24377165112743 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2027 ⟨4673932186466807046781,4673934652776557925138,24376611229573,24376622811864,p1515,true⟩) 4676235679735564599395 4676238147718081597485 24377153526356 24377165112743 = true :=
  Parallel.done (i:=2027) mask leaf

end Psi094.Range32.Chunks.C1515
