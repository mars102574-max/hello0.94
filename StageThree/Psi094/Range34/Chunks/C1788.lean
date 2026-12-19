import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1788
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8044675072
theorem step0 : Link 8044675072 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8044675072 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8044675072 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8044675072 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8044675072 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8044675072 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8044675072 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8044675072 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8044675072 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8044675072 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8044675072 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3836 (select marks 9) ⟨8845204363620910457323,8845209480807483926221,25077955822609,25077974814564,Data.p1788,true⟩) 8847508514292975140821 8847513633250413455254 25078242412458 25078261408509 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3836 ⟨8845204363620910457323,8845209480807483926221,25077955822609,25077974814564,Data.p1788,true⟩) 8847508514292975140821 8847513633250413455254 25078242412458 25078261408509 = true :=
  finish (i:=3836) mask leaf

end Psi094.Range34.Chunks.C1788
