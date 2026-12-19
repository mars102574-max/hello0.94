import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0991
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6373244928
theorem step0 : Link 6373244928 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6373244928 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6373244928 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6373244928 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6373244928 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6373244928 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6373244928 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6373244928 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6373244928 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3039 (select marks 7) ⟨7007469325624442602200,7007473135890907343247,24821879761355,24821895488798,Data.p0991,true⟩) 7009778273676650144401 7009782085440364685587 24822241499812 24822257231351 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3039 ⟨7007469325624442602200,7007473135890907343247,24821879761355,24821895488798,Data.p0991,true⟩) 7009778273676650144401 7009782085440364685587 24822241499812 24822257231351 = true :=
  finish (i:=3039) mask leaf

end Psi094.Range34.Chunks.C0991
