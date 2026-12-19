import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1183
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6775898112
theorem step0 : Link 6775898112 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6775898112 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6775898112 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6775898112 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6775898112 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6775898112 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6775898112 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6775898112 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6775898112 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3231 (select marks 7) ⟨7450193237558344241578,7450197342173885386554,24889238851419,24889255365294,Data.p1183,true⟩) 7452510018399457200706 7452514124583278981710 24889579096982 24889595614953 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3231 ⟨7450193237558344241578,7450197342173885386554,24889238851419,24889255365294,Data.p1183,true⟩) 7452510018399457200706 7452514124583278981710 24889579096982 24889595614953 = true :=
  finish (i:=3231) mask leaf

end Psi094.Range34.Chunks.C1183
