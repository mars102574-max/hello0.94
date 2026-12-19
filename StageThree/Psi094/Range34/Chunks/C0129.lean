import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0129
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4565499904
theorem step0 : Link 4565499904 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4565499904 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4565499904 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4565499904 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4565499904 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2177 (select marks 3) ⟨5019818919367071501172,5019821568750341481106,24455106004876,24455118201567,Data.p0129,true⟩) 5022125475383526231688 5022128125963840841861 24455610944631 24455623145418 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2177 ⟨5019818919367071501172,5019821568750341481106,24455106004876,24455118201567,Data.p0129,true⟩) 5022125475383526231688 5022128125963840841861 24455610944631 24455623145418 = true :=
  finish (i:=2177) mask leaf
end Psi094.Range34.Chunks.C0129
