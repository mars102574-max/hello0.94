import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0302
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4928307200
theorem step0 : Link 4928307200 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4928307200 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4928307200 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4928307200 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4928307200 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4928307200 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4928307200 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4928307200 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4928307200 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2350 (select marks 7) ⟨5418725754574196170322,5418728616337875574103,24539182536016,24539195441315,Data.p0302,true⟩) 5421030975041990555341 5421033838061092777657 24539650311322 24539663220717 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2350 ⟨5418725754574196170322,5418728616337875574103,24539182536016,24539195441315,Data.p0302,true⟩) 5421030975041990555341 5421033838061092777657 24539650311322 24539663220717 = true :=
  finish (i:=2350) mask leaf

end Psi094.Range34.Chunks.C0302
