import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1141
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6687817728
theorem step0 : Link 6687817728 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6687817728 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6687817728 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6687817728 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6687817728 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6687817728 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6687817728 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6687817728 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6687817728 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3189 (select marks 7) ⟨7353362970913566899203,7353367010102095159152,24874852618046,24874868959889,Data.p1141,true⟩) 7355665950478627597391 7355669991211473762534 24875197344065 24875213690004 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3189 ⟨7353362970913566899203,7353367010102095159152,24874852618046,24874868959889,Data.p1141,true⟩) 7355665950478627597391 7355669991211473762534 24875197344065 24875213690004 = true :=
  finish (i:=3189) mask leaf

end Psi094.Range34.Chunks.C1141
