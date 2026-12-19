import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0823
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6020923392
theorem step0 : Link 6020923392 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6020923392 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6020923392 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6020923392 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6020923392 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6020923392 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6020923392 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6020923392 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6020923392 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2871 (select marks 7) ⟨6620075125595935940254,6620078689383075591959,24759353029830,24759368069145,Data.p0823,true⟩) 6622380932413467098357 6622384497636201921416 24759735932310 24759750975721 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2871 ⟨6620075125595935940254,6620078689383075591959,24759353029830,24759368069145,Data.p0823,true⟩) 6622380932413467098357 6622384497636201921416 24759735932310 24759750975721 = true :=
  finish (i:=2871) mask leaf

end Psi094.Range34.Chunks.C0823
