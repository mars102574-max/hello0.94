import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0851
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6079643648
theorem step0 : Link 6079643648 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6079643648 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6079643648 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6079643648 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6079643648 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6079643648 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6079643648 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6079643648 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6079643648 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2899 (select marks 7) ⟨6684631784229240112692,6684635388453239644582,24770024213720,24770039367723,Data.p0851,true⟩) 6686933135244665975557 6686936740911888697546 24770403418552 24770418576651 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2899 ⟨6684631784229240112692,6684635388453239644582,24770024213720,24770039367723,Data.p0851,true⟩) 6686933135244665975557 6686936740911888697546 24770403418552 24770418576651 = true :=
  finish (i:=2899) mask leaf

end Psi094.Range34.Chunks.C0851
