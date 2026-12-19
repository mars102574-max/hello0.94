import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0305
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4934598656
theorem step0 : Link 4934598656 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4934598656 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4934598656 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4934598656 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4934598656 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4934598656 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4934598656 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4934598656 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4934598656 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2353 (select marks 7) ⟨5425642455861530216587,5425645321393074787445,24540585265321,24540598182908,Data.p0305,true⟩) 5427951292894559752002 5427954159684526605863 24541052444349 24541065366032 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2353 ⟨5425642455861530216587,5425645321393074787445,24540585265321,24540598182908,Data.p0305,true⟩) 5427951292894559752002 5427954159684526605863 24541052444349 24541065366032 = true :=
  finish (i:=2353) mask leaf

end Psi094.Range34.Chunks.C0305
