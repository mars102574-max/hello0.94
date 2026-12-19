import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1004
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6400507904
theorem step0 : Link 6400507904 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6400507904 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6400507904 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6400507904 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6400507904 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6400507904 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6400507904 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6400507904 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6400507904 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3052 (select marks 7) ⟨7037433358744028604124,7037437188463286427412,24826573103600,24826588884291,Data.p1004,true⟩) 7039740384783603767959 7039744216002159851006 24826933301470 24826949086257 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3052 ⟨7037433358744028604124,7037437188463286427412,24826573103600,24826588884291,Data.p1004,true⟩) 7039740384783603767959 7039744216002159851006 24826933301470 24826949086257 = true :=
  finish (i:=3052) mask leaf

end Psi094.Range34.Chunks.C1004
