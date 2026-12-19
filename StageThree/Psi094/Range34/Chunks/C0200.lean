import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0200
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4714397696
theorem step0 : Link 4714397696 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4714397696 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4714397696 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4714397696 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4714397696 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2248 (select marks 3) ⟨5183537811928081138310,5183540547251617617707,24490392622274,24490405109781,Data.p0200,true⟩) 5185843152308213448586 5185845888852356602188 24490881617661 24490894109264 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2248 ⟨5183537811928081138310,5183540547251617617707,24490392622274,24490405109781,Data.p0200,true⟩) 5185843152308213448586 5185845888852356602188 24490881617661 24490894109264 = true :=
  finish (i:=2248) mask leaf
end Psi094.Range34.Chunks.C0200
