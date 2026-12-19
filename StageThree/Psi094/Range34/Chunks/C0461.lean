import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0461
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5261754368
theorem step0 : Link 5261754368 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5261754368 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5261754368 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5261754368 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5261754368 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5261754368 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5261754368 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5261754368 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5261754368 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2509 (select marks 7) ⟨5785358500257066292625,5785361566240741151465,24611166003421,24611179559984,Data.p0461,true⟩) 5787665916041837019523 5787668983336858623281 24611604140667 24611617701326 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2509 ⟨5785358500257066292625,5785361566240741151465,24611166003421,24611179559984,Data.p0461,true⟩) 5787665916041837019523 5787668983336858623281 24611604140667 24611617701326 = true :=
  finish (i:=2509) mask leaf

end Psi094.Range34.Chunks.C0461
