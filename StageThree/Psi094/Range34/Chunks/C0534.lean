import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0534
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5414846464
theorem step0 : Link 5414846464 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5414846464 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5414846464 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5414846464 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5414846464 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5414846464 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5414846464 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5414846464 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5414846464 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2582 (select marks 7) ⟨5953666065539514304309,5953669228285613727735,24642699843604,24642713699175,Data.p0534,true⟩) 5955973849634608736372 5955977013717508428720 24643125595874 24643139455541 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2582 ⟨5953666065539514304309,5953669228285613727735,24642699843604,24642713699175,Data.p0534,true⟩) 5955973849634608736372 5955977013717508428720 24643125595874 24643139455541 = true :=
  finish (i:=2582) mask leaf

end Psi094.Range34.Chunks.C0534
