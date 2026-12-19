import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0138
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4584374272
theorem step0 : Link 4584374272 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4584374272 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4584374272 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4584374272 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4584374272 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2186 (select marks 3) ⟨5040565523089681584261,5040568183252204754470,24459642136267,24459654369822,Data.p0138,true⟩) 5042868519858807233487 5042871181219586008406 24460144997597 24460157235248 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2186 ⟨5040565523089681584261,5040568183252204754470,24459642136267,24459654369822,Data.p0138,true⟩) 5042868519858807233487 5042871181219586008406 24460144997597 24460157235248 = true :=
  finish (i:=2186) mask leaf
end Psi094.Range34.Chunks.C0138
