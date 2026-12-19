import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0459
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5257560064
theorem step0 : Link 5257560064 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5257560064 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5257560064 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5257560064 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5257560064 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5257560064 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5257560064 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5257560064 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5257560064 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2507 (select marks 7) ⟨5780739374317495279340,5780742437677158519069,24610289204786,24610302753157,Data.p0459,true⟩) 5783045305121188994646 5783048369790608102296 24610727691485 24610741243952 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2507 ⟨5780739374317495279340,5780742437677158519069,24610289204786,24610302753157,Data.p0459,true⟩) 5783045305121188994646 5783048369790608102296 24610727691485 24610741243952 = true :=
  finish (i:=2507) mask leaf

end Psi094.Range34.Chunks.C0459
