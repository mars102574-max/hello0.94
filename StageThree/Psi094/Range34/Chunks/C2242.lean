import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2242
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8996782080
theorem step0 : Link 8996782080 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8996782080 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8996782080 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8996782080 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8996782080 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8996782080 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8996782080 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8996782080 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8996782080 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8996782080 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8996782080 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4290 (select marks 9) ⟨9892057239166056878864,9892063201718249058041,25200942281076,25200963132615,Data.p2242,true⟩) 9894368958517638580812 9894374923005707300896 25201198545094 25201219400729 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4290 ⟨9892057239166056878864,9892063201718249058041,25200942281076,25200963132615,Data.p2242,true⟩) 9894368958517638580812 9894374923005707300896 25201198545094 25201219400729 = true :=
  finish (i:=4290) mask leaf

end Psi094.Range34.Chunks.C2242
