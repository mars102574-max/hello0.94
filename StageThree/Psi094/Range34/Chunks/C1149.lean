import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1149
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6704594944
theorem step0 : Link 6704594944 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6704594944 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6704594944 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6704594944 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6704594944 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6704594944 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6704594944 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6704594944 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6704594944 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3197 (select marks 7) ⟨7371800486400388930605,7371804537968645637913,24877607404635,24877623779246,Data.p1149,true⟩) 7374114555244066447116 7374118608367930831773 24877951268167 24877967646874 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3197 ⟨7371800486400388930605,7371804537968645637913,24877607404635,24877623779246,Data.p1149,true⟩) 7374114555244066447116 7374118608367930831773 24877951268167 24877967646874 = true :=
  finish (i:=3197) mask leaf

end Psi094.Range34.Chunks.C1149
