import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0096
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4496293888
theorem step0 : Link 4496293888 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4496293888 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4496293888 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4496293888 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4496293888 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2144 (select marks 3) ⟨4943706689029746998263,4943709299063251465463,24438311552290,24438323613813,Data.p0096,true⟩) 4946019530591210485891 4946022141813771807531 24438824262202 24438836327821 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2144 ⟨4943706689029746998263,4943709299063251465463,24438311552290,24438323613813,Data.p0096,true⟩) 4946019530591210485891 4946022141813771807531 24438824262202 24438836327821 = true :=
  finish (i:=2144) mask leaf
end Psi094.Range34.Chunks.C0096
