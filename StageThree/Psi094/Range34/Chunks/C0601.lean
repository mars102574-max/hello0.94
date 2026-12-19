import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0601
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5555355648
theorem step0 : Link 5555355648 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5555355648 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5555355648 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5555355648 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5555355648 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5555355648 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5555355648 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5555355648 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5555355648 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2649 (select marks 7) ⟨6108146366441253512058,6108149619506357065768,24670866875916,24670881005919,Data.p0601,true⟩) 6110457972054227860546 6110461226481433764885 24671281861787 24671295995886 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2649 ⟨6108146366441253512058,6108149619506357065768,24670866875916,24670881005919,Data.p0601,true⟩) 6110457972054227860546 6110461226481433764885 24671281861787 24671295995886 = true :=
  finish (i:=2649) mask leaf

end Psi094.Range34.Chunks.C0601
