import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0089
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4481613824
theorem step0 : Link 4481613824 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4481613824 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4481613824 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4481613824 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4481613824 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2137 (select marks 3) ⟨4927571893819668608637,4927574495567576081157,24434715872936,24434727905787,Data.p0089,true⟩) 4929876759261652857074 4929879362192134930052 24435230261907 24435242298854 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2137 ⟨4927571893819668608637,4927574495567576081157,24434715872936,24434727905787,Data.p0089,true⟩) 4929876759261652857074 4929879362192134930052 24435230261907 24435242298854 = true :=
  finish (i:=2137) mask leaf
end Psi094.Range34.Chunks.C0089
