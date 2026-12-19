import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0282
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4886364160
theorem step0 : Link 4886364160 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4886364160 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4886364160 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4886364160 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4886364160 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4886364160 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4886364160 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4886364160 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4886364160 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2330 (select marks 7) ⟨5372623075793550271953,5372625912418473459319,24529784992774,24529797816153,Data.p0282,true⟩) 5374924772570716454485 5374927610493584916916 24530256782482 24530269609957 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2330 ⟨5372623075793550271953,5372625912418473459319,24529784992774,24529797816153,Data.p0282,true⟩) 5374924772570716454485 5374927610493584916916 24530256782482 24530269609957 = true :=
  finish (i:=2330) mask leaf

end Psi094.Range34.Chunks.C0282
