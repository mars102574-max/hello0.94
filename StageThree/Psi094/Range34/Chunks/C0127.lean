import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0127
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4561305600
theorem step0 : Link 4561305600 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4561305600 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4561305600 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4561305600 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4561305600 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2175 (select marks 3) ⟨5015198503930010632093,5015201150916417947560,24454095429159,24454107617658,Data.p0127,true⟩) 5017513315803064226174 5017515963990123900602 24454600833122 24454613025717 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2175 ⟨5015198503930010632093,5015201150916417947560,24454095429159,24454107617658,Data.p0127,true⟩) 5017513315803064226174 5017515963990123900602 24454600833122 24454613025717 = true :=
  finish (i:=2175) mask leaf
end Psi094.Range34.Chunks.C0127
