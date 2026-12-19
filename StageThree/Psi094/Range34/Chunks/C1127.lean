import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1127
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6658457600
theorem step0 : Link 6658457600 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6658457600 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6658457600 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6658457600 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6658457600 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6658457600 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6658457600 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6658457600 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6658457600 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3175 (select marks 7) ⟨7321078908521357434713,7321082926078483991861,24870015070618,24870031355117,Data.p1127,true⟩) 7323377249638302088901 7323381268732760118590 24870361316461 24870377605056 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3175 ⟨7321078908521357434713,7321082926078483991861,24870015070618,24870031355117,Data.p1127,true⟩) 7323377249638302088901 7323381268732760118590 24870361316461 24870377605056 = true :=
  finish (i:=3175) mask leaf

end Psi094.Range34.Chunks.C1127
