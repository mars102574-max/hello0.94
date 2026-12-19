import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0097
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4498391040
theorem step0 : Link 4498391040 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4498391040 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4498391040 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4498391040 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4498391040 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2145 (select marks 3) ⟨4946019530591210485891,4946022141813771807531,24438824262202,24438836327821,Data.p0097,true⟩) 4948332347351294696341 4948334959763240762652 24439336733143 24439348802858 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2145 ⟨4946019530591210485891,4946022141813771807531,24438824262202,24438836327821,Data.p0097,true⟩) 4948332347351294696341 4948334959763240762652 24439336733143 24439348802858 = true :=
  finish (i:=2145) mask leaf
end Psi094.Range34.Chunks.C0097
