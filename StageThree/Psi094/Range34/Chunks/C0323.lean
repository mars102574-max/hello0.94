import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0323
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4972347392
theorem step0 : Link 4972347392 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4972347392 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4972347392 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4972347392 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4972347392 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4972347392 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4972347392 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4972347392 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4972347392 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2371 (select marks 7) ⟨5467155335853609718282,5467158224064061415704,24548964266309,24548977257624,Data.p0323,true⟩) 5469456933442361356332 5469459822913450977823 24549427899367 24549440894778 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2371 ⟨5467155335853609718282,5467158224064061415704,24548964266309,24548977257624,Data.p0323,true⟩) 5469456933442361356332 5469459822913450977823 24549427899367 24549440894778 = true :=
  finish (i:=2371) mask leaf

end Psi094.Range34.Chunks.C0323
