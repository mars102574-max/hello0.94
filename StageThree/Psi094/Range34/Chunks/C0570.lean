import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0570
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5490343936
theorem step0 : Link 5490343936 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5490343936 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5490343936 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5490343936 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5490343936 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5490343936 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5490343936 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5490343936 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5490343936 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2618 (select marks 7) ⟨6036678569110996247892,6036681780231919493565,24657924004691,24657938007718,Data.p0570,true⟩) 6038981293620889525154 6038984506088130697991 24658343903542 24658357910665 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2618 ⟨6036678569110996247892,6036681780231919493565,24657924004691,24657938007718,Data.p0570,true⟩) 6038981293620889525154 6038984506088130697991 24658343903542 24658357910665 = true :=
  finish (i:=2618) mask leaf

end Psi094.Range34.Chunks.C0570
