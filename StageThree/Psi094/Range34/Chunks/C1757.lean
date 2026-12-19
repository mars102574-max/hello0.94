import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1757
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7979663360
theorem step0 : Link 7979663360 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7979663360 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7979663360 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7979663360 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7979663360 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7979663360 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7979663360 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7979663360 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7979663360 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7979663360 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7979663360 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3805 (select marks 9) ⟨8773704779567649589021,8773709841333673758087,25069034281276,25069053146255,Data.p1757,true⟩) 8776014616046241624014 8776019679581408117407 25069323205737 25069342074812 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3805 ⟨8773704779567649589021,8773709841333673758087,25069034281276,25069053146255,Data.p1757,true⟩) 8776014616046241624014 8776019679581408117407 25069323205737 25069342074812 = true :=
  finish (i:=3805) mask leaf

end Psi094.Range34.Chunks.C1757
