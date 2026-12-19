import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0039
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4376756224
theorem step0 : Link 4376756224 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4376756224 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4376756224 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4376756224 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4376756224 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2087 (select marks 3) ⟨4812307131233248410788,4812309674237890458919,24408684674226,24408696502277,Data.p0039,true⟩) 4814613776797185277195 4814616320968367001520 24409211383956 24409223216103 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2087 ⟨4812307131233248410788,4812309674237890458919,24408684674226,24408696502277,Data.p0039,true⟩) 4814613776797185277195 4814616320968367001520 24409211383956 24409223216103 = true :=
  finish (i:=2087) mask leaf
end Psi094.Range34.Chunks.C0039
