import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0098
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4500488192
theorem step0 : Link 4500488192 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4500488192 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4500488192 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4500488192 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4500488192 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2146 (select marks 3) ⟨4948332347351294696341,4948334959763240762652,24439336733143,24439348802858,Data.p0098,true⟩) 4950642157658107844721 4950644771258245188027 24439848965335 24439861039146 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2146 ⟨4948332347351294696341,4948334959763240762652,24439336733143,24439348802858,Data.p0098,true⟩) 4950642157658107844721 4950644771258245188027 24439848965335 24439861039146 = true :=
  finish (i:=2146) mask leaf
end Psi094.Range34.Chunks.C0098
