import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0908
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6199181312
theorem step0 : Link 6199181312 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6199181312 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6199181312 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6199181312 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6199181312 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6199181312 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6199181312 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6199181312 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6199181312 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2956 (select marks 7) ⟨6816106127359134248283,6816109814680342332694,24791432830690,24791448218165,Data.p0908,true⟩) 6818413024645956778244 6818416713433421998071 24791804724574 24791820116145 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2956 ⟨6816106127359134248283,6816109814680342332694,24791432830690,24791448218165,Data.p0908,true⟩) 6818413024645956778244 6818416713433421998071 24791804724574 24791820116145 = true :=
  finish (i:=2956) mask leaf

end Psi094.Range34.Chunks.C0908
