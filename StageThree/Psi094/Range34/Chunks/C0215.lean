import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0215
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4745854976
theorem step0 : Link 4745854976 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4745854976 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4745854976 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4745854976 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4745854976 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2263 (select marks 3) ⟨5218133603443726360016,5218136357120497496151,24497704815652,24497717364599,Data.p0215,true⟩) 5220444519369351243804 5220447274274800170875 24498190570496 24498203123539 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2263 ⟨5218133603443726360016,5218136357120497496151,24497704815652,24497717364599,Data.p0215,true⟩) 5220444519369351243804 5220447274274800170875 24498190570496 24498203123539 = true :=
  finish (i:=2263) mask leaf
end Psi094.Range34.Chunks.C0215
