import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0739
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5844762624
theorem step0 : Link 5844762624 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5844762624 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5844762624 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5844762624 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5844762624 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5844762624 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5844762624 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5844762624 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5844762624 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2787 (select marks 7) ⟨6426382592682810883359,6426386036992630047173,24726703623401,24726718318652,Data.p0739,true⟩) 6428685866373786254296 6428689312088722167129 24727098064546 24727112763893 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2787 ⟨6426382592682810883359,6426386036992630047173,24726703623401,24726718318652,Data.p0739,true⟩) 6428685866373786254296 6428689312088722167129 24727098064546 24727112763893 = true :=
  finish (i:=2787) mask leaf

end Psi094.Range34.Chunks.C0739
