import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0814
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6002049024
theorem step0 : Link 6002049024 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6002049024 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6002049024 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6002049024 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6002049024 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6002049024 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6002049024 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6002049024 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6002049024 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2862 (select marks 7) ⟨6599325547999132484727,6599329098878087731683,24755900893630,24755915896081,Data.p0814,true⟩) 6601630909631427721817 6601634461943168709532 24756285000005 24756300006552 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2862 ⟨6599325547999132484727,6599329098878087731683,24755900893630,24755915896081,Data.p0814,true⟩) 6601630909631427721817 6601634461943168709532 24756285000005 24756300006552 = true :=
  finish (i:=2862) mask leaf

end Psi094.Range34.Chunks.C0814
