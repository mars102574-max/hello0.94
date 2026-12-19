import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0824
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6023020544
theorem step0 : Link 6023020544 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6023020544 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6023020544 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6023020544 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6023020544 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6023020544 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6023020544 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6023020544 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6023020544 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2872 (select marks 7) ⟨6622380932413467098357,6622384497636201921416,24759735932310,24759750975721,Data.p0824,true⟩) 6624688768096644299598 6624692334757514191789 24760118701491 24760133748998 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2872 ⟨6622380932413467098357,6622384497636201921416,24759735932310,24759750975721,Data.p0824,true⟩) 6624688768096644299598 6624692334757514191789 24760118701491 24760133748998 = true :=
  finish (i:=2872) mask leaf

end Psi094.Range34.Chunks.C0824
