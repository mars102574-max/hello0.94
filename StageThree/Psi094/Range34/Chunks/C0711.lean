import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0711
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5786042368
theorem step0 : Link 5786042368 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5786042368 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5786042368 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5786042368 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5786042368 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5786042368 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5786042368 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5786042368 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5786042368 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2759 (select marks 7) ⟨6361829774179437952552,6361833179157949502166,24715601425850,24715616006413,Data.p0711,true⟩) 6364131396025013888289 6364134802397920847800 24715999869324 24716014453983 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2759 ⟨6361829774179437952552,6361833179157949502166,24715601425850,24715616006413,Data.p0711,true⟩) 6364131396025013888289 6364134802397920847800 24715999869324 24716014453983 = true :=
  finish (i:=2759) mask leaf

end Psi094.Range34.Chunks.C0711
