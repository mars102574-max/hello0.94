import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0828
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6031409152
theorem step0 : Link 6031409152 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6031409152 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6031409152 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6031409152 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6031409152 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6031409152 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6031409152 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6031409152 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6031409152 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2876 (select marks 7) ⟨6631605680056981632439,6631609251028386009998,24761266210156,24761281269951,Data.p0828,true⟩) 6633912085986229745262 6633915658395338704347 24761648447063 24761663510954 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2876 ⟨6631605680056981632439,6631609251028386009998,24761266210156,24761281269951,Data.p0828,true⟩) 6633912085986229745262 6633915658395338704347 24761648447063 24761663510954 = true :=
  finish (i:=2876) mask leaf

end Psi094.Range34.Chunks.C0828
