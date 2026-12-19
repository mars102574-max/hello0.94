import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0163
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4636803072
theorem step0 : Link 4636803072 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4636803072 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4636803072 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4636803072 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4636803072 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2211 (select marks 3) ⟨5098221450376984943520,5098224140724684762345,24472145184848,24472157520803,Data.p0163,true⟩) 5100519909855076806419 5100522601407163431563 24472642361526 24472654701577 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2211 ⟨5098221450376984943520,5098224140724684762345,24472145184848,24472157520803,Data.p0163,true⟩) 5100519909855076806419 5100522601407163431563 24472642361526 24472654701577 = true :=
  finish (i:=2211) mask leaf
end Psi094.Range34.Chunks.C0163
