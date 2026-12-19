import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1150
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6706692096
theorem step0 : Link 6706692096 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6706692096 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6706692096 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6706692096 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6706692096 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6706692096 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6706692096 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6706692096 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6706692096 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3198 (select marks 7) ⟨7374114555244066447116,7374118608367930831773,24877951268167,24877967646874,Data.p1150,true⟩) 7376416677219650975927 7376420731892509506642 24878295024182 24878311406985 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3198 ⟨7374114555244066447116,7374118608367930831773,24877951268167,24877967646874,Data.p1150,true⟩) 7376416677219650975927 7376420731892509506642 24878295024182 24878311406985 = true :=
  finish (i:=3198) mask leaf

end Psi094.Range34.Chunks.C1150
