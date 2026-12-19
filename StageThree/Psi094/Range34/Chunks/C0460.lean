import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0460
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5259657216
theorem step0 : Link 5259657216 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5259657216 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5259657216 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5259657216 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5259657216 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5259657216 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5259657216 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5259657216 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5259657216 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2508 (select marks 7) ⟨5783045305121188994646,5783048369790608102296,24610727691485,24610741243952,Data.p0460,true⟩) 5785358500257066292625 5785361566240741151465 24611166003421 24611179559984 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2508 ⟨5783045305121188994646,5783048369790608102296,24610727691485,24610741243952,Data.p0460,true⟩) 5785358500257066292625 5785361566240741151465 24611166003421 24611179559984 = true :=
  finish (i:=2508) mask leaf

end Psi094.Range34.Chunks.C0460
