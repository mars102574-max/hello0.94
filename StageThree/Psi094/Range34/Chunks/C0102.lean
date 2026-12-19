import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0102
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4508876800
theorem step0 : Link 4508876800 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4508876800 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4508876800 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4508876800 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4508876800 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2150 (select marks 3) ⟨4957554293878450549830,4957556911036270425225,24441384231640,24441396317739,Data.p0102,true⟩) 4959859898214801657000 4959862516559995659831 24441895511059 24441907601254 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2150 ⟨4957554293878450549830,4957556911036270425225,24441384231640,24441396317739,Data.p0102,true⟩) 4959859898214801657000 4959862516559995659831 24441895511059 24441907601254 = true :=
  finish (i:=2150) mask leaf
end Psi094.Range34.Chunks.C0102
