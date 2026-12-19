import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0533
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5412749312
theorem step0 : Link 5412749312 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5412749312 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5412749312 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5412749312 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5412749312 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5412749312 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5412749312 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5412749312 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5412749312 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2581 (select marks 7) ⟨5951354932973709182823,5951358094381470684432,24642273926409,24642287777884,Data.p0533,true⟩) 5953666065539514304309 5953669228285613727735 24642699843604 24642713699175 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2581 ⟨5951354932973709182823,5951358094381470684432,24642273926409,24642287777884,Data.p0533,true⟩) 5953666065539514304309 5953669228285613727735 24642699843604 24642713699175 = true :=
  finish (i:=2581) mask leaf

end Psi094.Range34.Chunks.C0533
