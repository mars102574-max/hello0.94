import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1208
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 6828326912
theorem step0 : Link 6828326912 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6828326912 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6828326912 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6828326912 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6828326912 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6828326912 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6828326912 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6828326912 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 6828326912 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 6828326912 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 6828326912 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3256 (select marks 9) ⟨7507852115270538049889,7507856259057987051330,24897713561862,24897730178137,Data.p1208,true⟩) 7510157908157184459024 7510162053514192093244 24898051195356 24898067815727 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3256 ⟨7507852115270538049889,7507856259057987051330,24897713561862,24897730178137,Data.p1208,true⟩) 7510157908157184459024 7510162053514192093244 24898051195356 24898067815727 = true :=
  finish (i:=3256) mask leaf

end Psi094.Range34.Chunks.C1208
