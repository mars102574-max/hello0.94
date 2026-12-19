import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0016
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4328521728
theorem step0 : Link 4328521728 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4328521728 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4328521728 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4328521728 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4328521728 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2064 (select marks 3) ⟨4759241580722307079496,4759244096983472536260,24396500183758,24396511917601,Data.p0016,true⟩) 4761557248592773878965 4761559766017241056932 24397032761440 24397044499379 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2064 ⟨4759241580722307079496,4759244096983472536260,24396500183758,24396511917601,Data.p0016,true⟩) 4761557248592773878965 4761559766017241056932 24397032761440 24397044499379 = true :=
  finish (i:=2064) mask leaf
end Psi094.Range34.Chunks.C0016
