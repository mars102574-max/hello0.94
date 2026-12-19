import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0809
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5991563264
theorem step0 : Link 5991563264 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5991563264 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5991563264 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5991563264 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5991563264 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5991563264 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5991563264 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5991563264 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5991563264 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2857 (select marks 7) ⟨6587799462577521293665,6587803006299700821997,24753978346375,24753993328346,Data.p0809,true⟩) 6590101885097464991416 6590105430248569892355 24754363124857 24754378110924 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2857 ⟨6587799462577521293665,6587803006299700821997,24753978346375,24753993328346,Data.p0809,true⟩) 6590101885097464991416 6590105430248569892355 24754363124857 24754378110924 = true :=
  finish (i:=2857) mask leaf

end Psi094.Range34.Chunks.C0809
