import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0015
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4326424576
theorem step0 : Link 4326424576 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4326424576 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4326424576 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4326424576 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4326424576 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2063 (select marks 3) ⟨4756941284292305993888,4756943799398241494300,24395967347984,24395979077731,Data.p0015,true⟩) 4759241580722307079496 4759244096983472536260 24396500183758 24396511917601 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2063 ⟨4756941284292305993888,4756943799398241494300,24395967347984,24395979077731,Data.p0015,true⟩) 4759241580722307079496 4759244096983472536260 24396500183758 24396511917601 = true :=
  finish (i:=2063) mask leaf
end Psi094.Range34.Chunks.C0015
