import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1164
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6736052224
theorem step0 : Link 6736052224 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6736052224 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6736052224 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6736052224 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6736052224 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6736052224 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6736052224 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6736052224 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6736052224 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3212 (select marks 7) ⟨7406379499008744280529,7406383573868047374152,24882754099610,24882770535661,Data.p1164,true⟩) 7408683185104248406951 7408687261516351367555 24883096357534 24883112797681 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3212 ⟨7406379499008744280529,7406383573868047374152,24882754099610,24882770535661,Data.p1164,true⟩) 7408683185104248406951 7408687261516351367555 24883096357534 24883112797681 = true :=
  finish (i:=3212) mask leaf

end Psi094.Range34.Chunks.C1164
