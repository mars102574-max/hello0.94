import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0017
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4330618880
theorem step0 : Link 4330618880 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4330618880 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4330618880 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4330618880 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4330618880 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2065 (select marks 3) ⟨4761557248592773878965,4761559766017241056932,24397032761440,24397044499379,Data.p0017,true⟩) 4763864440194388957708 4763866958778232146895 24397565081275 24397576823310 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2065 ⟨4761557248592773878965,4761559766017241056932,24397032761440,24397044499379,Data.p0017,true⟩) 4763864440194388957708 4763866958778232146895 24397565081275 24397576823310 = true :=
  finish (i:=2065) mask leaf
end Psi094.Range34.Chunks.C0017
