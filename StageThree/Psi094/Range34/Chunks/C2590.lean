import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2590
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9726590976
theorem step0 : Link 9726590976 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9726590976 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9726590976 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9726590976 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9726590976 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9726590976 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9726590976 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9726590976 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9726590976 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9726590976 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9726590976 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4638 (select marks 9) ⟨10694545121680897854892,10694551781915264090073,25286699464719,25286721741666,Data.p2590,true⟩) 10696850154204062730096 10696856816508239060176 25286936502527 25286958783570 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4638 ⟨10694545121680897854892,10694551781915264090073,25286699464719,25286721741666,Data.p2590,true⟩) 10696850154204062730096 10696856816508239060176 25286936502527 25286958783570 = true :=
  finish (i:=4638) mask leaf

end Psi094.Range34.Chunks.C2590
