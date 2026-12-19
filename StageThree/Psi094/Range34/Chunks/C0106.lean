import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0106
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4517265408
theorem step0 : Link 4517265408 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4517265408 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4517265408 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4517265408 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4517265408 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2154 (select marks 3) ⟨4966779102397044850892,4966781724307642953576,24443427924362,24443440026845,Data.p0106,true⟩) 4969085901677005052257 4969088524776939833971 24443938254550 24443950361129 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2154 ⟨4966779102397044850892,4966781724307642953576,24443427924362,24443440026845,Data.p0106,true⟩) 4969085901677005052257 4969088524776939833971 24443938254550 24443950361129 = true :=
  finish (i:=2154) mask leaf
end Psi094.Range34.Chunks.C0106
