import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0208
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4731174912
theorem step0 : Link 4731174912 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4731174912 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4731174912 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4731174912 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4731174912 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2256 (select marks 3) ⟨5201987737008247487753,5201990482109983358369,24494298509510,24494311029785,Data.p0208,true⟩) 5204296506810301132524 5204299253137193953033 24494785771246 24494798295617 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2256 ⟨5201987737008247487753,5201990482109983358369,24494298509510,24494311029785,Data.p0208,true⟩) 5204296506810301132524 5204299253137193953033 24494785771246 24494798295617 = true :=
  finish (i:=2256) mask leaf
end Psi094.Range34.Chunks.C0208
