import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0660
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5679087616
theorem step0 : Link 5679087616 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5679087616 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5679087616 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5679087616 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5679087616 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5679087616 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5679087616 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5679087616 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5679087616 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2708 (select marks 7) ⟨6244243729676871184457,6244247063706394898474,24695086930598,24695101302265,Data.p0660,true⟩) 6246552924468772288217 6246556259879547375435 24695492876644 24695507252407 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2708 ⟨6244243729676871184457,6244247063706394898474,24695086930598,24695101302265,Data.p0660,true⟩) 6246552924468772288217 6246556259879547375435 24695492876644 24695507252407 = true :=
  finish (i:=2708) mask leaf

end Psi094.Range34.Chunks.C0660
