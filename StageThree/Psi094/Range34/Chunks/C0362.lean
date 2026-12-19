import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0362
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5054136320
theorem step0 : Link 5054136320 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5054136320 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5054136320 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5054136320 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5054136320 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5054136320 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5054136320 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5054136320 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5054136320 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2410 (select marks 7) ⟨5557063556946491522863,5557066494711114525729,24566902636824,24566915787883,Data.p0362,true⟩) 5559371835337900717981 5559374774380215823350 24567358768620 24567371923775 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2410 ⟨5557063556946491522863,5557066494711114525729,24566902636824,24566915787883,Data.p0362,true⟩) 5559371835337900717981 5559374774380215823350 24567358768620 24567371923775 = true :=
  finish (i:=2410) mask leaf

end Psi094.Range34.Chunks.C0362
