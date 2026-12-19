import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0325
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4976541696
theorem step0 : Link 4976541696 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4976541696 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4976541696 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4976541696 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4976541696 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4976541696 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4976541696 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4976541696 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4976541696 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2373 (select marks 7) ⟨5471764736452354633530,5471767627187824308093,24549891337007,24549904336514,Data.p0325,true⟩) 5474072975818409958385 5474075867818842138187 24550354579389 24550367582992 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2373 ⟨5471764736452354633530,5471767627187824308093,24549891337007,24549904336514,Data.p0325,true⟩) 5474072975818409958385 5474075867818842138187 24550354579389 24550367582992 = true :=
  finish (i:=2373) mask leaf

end Psi094.Range34.Chunks.C0325
