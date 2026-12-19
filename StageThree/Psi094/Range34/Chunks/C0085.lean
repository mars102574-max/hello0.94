import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0085
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4473225216
theorem step0 : Link 4473225216 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4473225216 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4473225216 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4473225216 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4473225216 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2133 (select marks 3) ⟨4918352770556998053638,4918355367578133050096,24432655907157,24432667923624,Data.p0085,true⟩) 4920654668658512575075 4920657266859350987766 24433171260536 24433183281099 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2133 ⟨4918352770556998053638,4918355367578133050096,24432655907157,24432667923624,Data.p0085,true⟩) 4920654668658512575075 4920657266859350987766 24433171260536 24433183281099 = true :=
  finish (i:=2133) mask leaf
end Psi094.Range34.Chunks.C0085
