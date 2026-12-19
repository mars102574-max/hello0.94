import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0050
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4399824896
theorem step0 : Link 4399824896 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4399824896 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4399824896 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4399824896 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4399824896 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2098 (select marks 3) ⟨4837661246486734656161,4837663802367690930002,24414464650159,24414476523266,Data.p0050,true⟩) 4839964873600076375530 4839967430649766974706 24414988598949 24415000476152 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2098 ⟨4837661246486734656161,4837663802367690930002,24414464650159,24414476523266,Data.p0050,true⟩) 4839964873600076375530 4839967430649766974706 24414988598949 24415000476152 = true :=
  finish (i:=2098) mask leaf
end Psi094.Range34.Chunks.C0050
