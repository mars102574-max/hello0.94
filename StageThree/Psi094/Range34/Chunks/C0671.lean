import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0671
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5702156288
theorem step0 : Link 5702156288 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5702156288 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5702156288 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5702156288 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5702156288 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5702156288 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5702156288 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5702156288 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5702156288 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2719 (select marks 7) ⟨6269598907342486597668,6269602256557473394545,24699544115091,24699558531814,Data.p0671,true⟩) 6271905307883016736599 6271908658481401297343 24699948419144 24699962839963 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2719 ⟨6269598907342486597668,6269602256557473394545,24699544115091,24699558531814,Data.p0671,true⟩) 6271905307883016736599 6271908658481401297343 24699948419144 24699962839963 = true :=
  finish (i:=2719) mask leaf

end Psi094.Range34.Chunks.C0671
