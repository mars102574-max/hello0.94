import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0266
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4852809728
theorem step0 : Link 4852809728 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4852809728 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4852809728 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4852809728 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4852809728 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4852809728 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4852809728 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4852809728 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4852809728 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2314 (select marks 7) ⟨5335718897843040011390,5335721714526191754021,24522208694639,24522221452482,Data.p0266,true⟩) 5338022965525128654590 5338025783450753994240 24522683745816 24522696507755 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2314 ⟨5335718897843040011390,5335721714526191754021,24522208694639,24522221452482,Data.p0266,true⟩) 5338022965525128654590 5338025783450753994240 24522683745816 24522696507755 = true :=
  finish (i:=2314) mask leaf

end Psi094.Range34.Chunks.C0266
