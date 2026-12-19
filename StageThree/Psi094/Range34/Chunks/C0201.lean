import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0201
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4716494848
theorem step0 : Link 4716494848 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4716494848 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4716494848 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4716494848 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4716494848 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2249 (select marks 3) ⟨5185843152308213448586,5185845888852356602188,24490881617661,24490894109264,Data.p0201,true⟩) 5188153669655038282728 5188156407422866563615 24491370395669 24491382891368 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2249 ⟨5185843152308213448586,5185845888852356602188,24490881617661,24490894109264,Data.p0201,true⟩) 5188153669655038282728 5188156407422866563615 24491370395669 24491382891368 = true :=
  finish (i:=2249) mask leaf
end Psi094.Range34.Chunks.C0201
