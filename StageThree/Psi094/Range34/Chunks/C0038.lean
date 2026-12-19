import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0038
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4374659072
theorem step0 : Link 4374659072 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4374659072 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4374659072 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4374659072 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4374659072 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2086 (select marks 3) ⟨4809995190029513907230,4809997731865265254401,24408157712057,24408169536012,Data.p0038,true⟩) 4812307131233248410788 4812309674237890458919 24408684674226 24408696502277 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2086 ⟨4809995190029513907230,4809997731865265254401,24408157712057,24408169536012,Data.p0038,true⟩) 4812307131233248410788 4812309674237890458919 24408684674226 24408696502277 = true :=
  finish (i:=2086) mask leaf
end Psi094.Range34.Chunks.C0038
