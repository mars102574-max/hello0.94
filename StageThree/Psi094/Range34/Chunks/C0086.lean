import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0086
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4475322368
theorem step0 : Link 4475322368 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4475322368 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4475322368 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4475322368 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4475322368 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2134 (select marks 3) ⟨4920654668658512575075,4920657266859350987766,24433171260536,24433183281099,Data.p0086,true⟩) 4922955320286311223601 4922957919666564970800 24433686372476 24433698397135 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2134 ⟨4920654668658512575075,4920657266859350987766,24433171260536,24433183281099,Data.p0086,true⟩) 4922955320286311223601 4922957919666564970800 24433686372476 24433698397135 = true :=
  finish (i:=2134) mask leaf
end Psi094.Range34.Chunks.C0086
