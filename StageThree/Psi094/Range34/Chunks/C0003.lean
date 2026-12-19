import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0003
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4301258752
theorem step0 : Link 4301258752 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4301258752 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4301258752 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4301258752 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4301258752 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2051 (select marks 3) ⟨4729273295086064651147,4729275796290149463113,24389553095731,24389564776326,Data.p0003,true⟩) 4731571864981696873232 4731574367336103022855 24390089048275 24390100732966 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2051 ⟨4729273295086064651147,4729275796290149463113,24389553095731,24389564776326,Data.p0003,true⟩) 4731571864981696873232 4731574367336103022855 24390089048275 24390100732966 = true :=
  finish (i:=2051) mask leaf
end Psi094.Range34.Chunks.C0003
