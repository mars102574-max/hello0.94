import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0132
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4571791360
theorem step0 : Link 4571791360 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4571791360 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4571791360 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4571791360 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4571791360 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2180 (select marks 3) ⟨5026741701586940932453,5026744354563988112633,24456620129001,24456632337980,Data.p0132,true⟩) 5029044866387863546843 5029047520561221002398 24457124374042 24457136587117 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2180 ⟨5026741701586940932453,5026744354563988112633,24456620129001,24456632337980,Data.p0132,true⟩) 5029044866387863546843 5029047520561221002398 24457124374042 24457136587117 = true :=
  finish (i:=2180) mask leaf
end Psi094.Range34.Chunks.C0132
