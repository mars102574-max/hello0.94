import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0348
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5024776192
theorem step0 : Link 5024776192 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5024776192 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5024776192 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5024776192 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5024776192 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5024776192 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5024776192 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5024776192 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5024776192 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2396 (select marks 7) ⟨5524804808724013665552,5524807728668467084996,24560496842692,24560509936407,Data.p0348,true⟩) 5527114094158989176805 5527117015376884441784 24560955639159 24560968736970 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2396 ⟨5524804808724013665552,5524807728668467084996,24560496842692,24560509936407,Data.p0348,true⟩) 5527114094158989176805 5527117015376884441784 24560955639159 24560968736970 = true :=
  finish (i:=2396) mask leaf

end Psi094.Range34.Chunks.C0348
