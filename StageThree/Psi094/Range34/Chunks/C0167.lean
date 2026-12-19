import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0167
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4645191680
theorem step0 : Link 4645191680 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4645191680 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4645191680 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4645191680 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4645191680 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2215 (select marks 3) ⟨5107447518469458547323,5107450213653636940178,24474132544096,24474144896435,Data.p0167,true⟩) 5109744169911195344477 5109746866300165090084 24474628823141 24474641179576 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2215 ⟨5107447518469458547323,5107450213653636940178,24474132544096,24474144896435,Data.p0167,true⟩) 5109744169911195344477 5109746866300165090084 24474628823141 24474641179576 = true :=
  finish (i:=2215) mask leaf
end Psi094.Range34.Chunks.C0167
