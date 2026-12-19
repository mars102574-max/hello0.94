import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2085
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8667529216
theorem step0 : Link 8667529216 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8667529216 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8667529216 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8667529216 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8667529216 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8667529216 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8667529216 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8667529216 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8667529216 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8667529216 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8667529216 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4133 (select marks 9) ⟨9530047166053840444539,9530052828274346407558,25159949369162,25159969577629,Data.p2085,true⟩) 9532357478009590344907 9532363142118364654066 25160215366787 25160235579350 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4133 ⟨9530047166053840444539,9530052828274346407558,25159949369162,25159969577629,Data.p2085,true⟩) 9532357478009590344907 9532363142118364654066 25160215366787 25160235579350 = true :=
  finish (i:=4133) mask leaf

end Psi094.Range34.Chunks.C2085
