import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0228
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4773117952
theorem step0 : Link 4773117952 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4773117952 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4773117952 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4773117952 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4773117952 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2276 (select marks 3) ⟨5248106531762630815517,5248109301404030696378,24504002950830,24504015553025,Data.p0228,true⟩) 5250415640230247381277 5250418411103829291912 24504485931745 24504498538036 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2276 ⟨5248106531762630815517,5248109301404030696378,24504002950830,24504015553025,Data.p0228,true⟩) 5250415640230247381277 5250418411103829291912 24504485931745 24504498538036 = true :=
  finish (i:=2276) mask leaf
end Psi094.Range34.Chunks.C0228
