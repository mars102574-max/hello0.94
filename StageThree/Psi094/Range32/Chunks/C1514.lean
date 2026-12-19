import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1514
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4248829952
theorem step0 : Link 4248829952 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4248829952 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4248829952 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4248829952 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4248829952 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2026 (select marks 3) ⟨4671624283387734413508,4671626748550925984967,24376068665188,24376080243383,p1514,true⟩) 4673932186466807046781 4673934652776557925138 24376611229573 24376622811864 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2026 ⟨4671624283387734413508,4671626748550925984967,24376068665188,24376080243383,p1514,true⟩) 4673932186466807046781 4673934652776557925138 24376611229573 24376622811864 = true :=
  Parallel.done (i:=2026) mask leaf

end Psi094.Range32.Chunks.C1514
