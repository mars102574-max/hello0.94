import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1851
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8176795648
theorem step0 : Link 8176795648 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8176795648 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8176795648 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8176795648 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8176795648 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8176795648 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8176795648 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8176795648 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8176795648 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8176795648 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8176795648 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3899 (select marks 9) ⟨8990453941185942200121,8990459171286022356612,25095866656316,25095885906319,Data.p1851,true⟩) 8992758118565248044741 8992763350463946399262 25096148615990 25096167870089 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3899 ⟨8990453941185942200121,8990459171286022356612,25095866656316,25095885906319,Data.p1851,true⟩) 8992758118565248044741 8992763350463946399262 25096148615990 25096167870089 = true :=
  finish (i:=3899) mask leaf

end Psi094.Range34.Chunks.C1851
