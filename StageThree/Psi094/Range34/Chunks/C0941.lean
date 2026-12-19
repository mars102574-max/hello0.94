import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0941
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6268387328
theorem step0 : Link 6268387328 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6268387328 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6268387328 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6268387328 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6268387328 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6268387328 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6268387328 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6268387328 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6268387328 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2989 (select marks 7) ⟨6892167348223770466803,6892171084075158372906,24803639394607,24803654917250,Data.p0941,true⟩) 6894479498601451658796 6894483235934002001997 24804007183258 24804022709997 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2989 ⟨6892167348223770466803,6892171084075158372906,24803639394607,24803654917250,Data.p0941,true⟩) 6894479498601451658796 6894483235934002001997 24804007183258 24804022709997 = true :=
  finish (i:=2989) mask leaf

end Psi094.Range34.Chunks.C0941
