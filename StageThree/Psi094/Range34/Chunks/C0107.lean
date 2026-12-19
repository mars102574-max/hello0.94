import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0107
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4519362560
theorem step0 : Link 4519362560 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4519362560 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4519362560 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4519362560 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4519362560 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2155 (select marks 3) ⟨4969085901677005052257,4969088524776939833971,24443938254550,24443950361129,Data.p0107,true⟩) 4971386039143211987546 4971388663429405922931 24444448347977 24444460458652 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2155 ⟨4969085901677005052257,4969088524776939833971,24443938254550,24443950361129,Data.p0107,true⟩) 4971386039143211987546 4971388663429405922931 24444448347977 24444460458652 = true :=
  finish (i:=2155) mask leaf
end Psi094.Range34.Chunks.C0107
