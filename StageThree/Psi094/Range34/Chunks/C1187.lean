import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1187
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6784286720
theorem step0 : Link 6784286720 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6784286720 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6784286720 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6784286720 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6784286720 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6784286720 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6784286720 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6784286720 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6784286720 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3235 (select marks 7) ⟨7459432673761571104091,7459436784638313734289,24890599202374,24890615732633,Data.p1187,true⟩) 7461735057478340467144 7461739169916199796561 24890939027286 24890955561641 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3235 ⟨7459432673761571104091,7459436784638313734289,24890599202374,24890615732633,Data.p1187,true⟩) 7461735057478340467144 7461739169916199796561 24890939027286 24890955561641 = true :=
  finish (i:=3235) mask leaf

end Psi094.Range34.Chunks.C1187
