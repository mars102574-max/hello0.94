import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0047
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4393533440
theorem step0 : Link 4393533440 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4393533440 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4393533440 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4393533440 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4393533440 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2095 (select marks 3) ⟨4830749465624237279949,4830752018000539624207,24412891304052,24412903164871,Data.p0047,true⟩) 4833050905794039783311 4833053459336958790506 24413416002949 24413427867864 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2095 ⟨4830749465624237279949,4830752018000539624207,24412891304052,24412903164871,Data.p0047,true⟩) 4833050905794039783311 4833053459336958790506 24413416002949 24413427867864 = true :=
  finish (i:=2095) mask leaf
end Psi094.Range34.Chunks.C0047
