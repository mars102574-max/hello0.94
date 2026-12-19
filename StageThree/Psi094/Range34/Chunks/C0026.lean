import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0026
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4349493248
theorem step0 : Link 4349493248 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4349493248 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4349493248 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4349493248 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4349493248 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2074 (select marks 3) ⟨4782311337844655055214,4782313865710302602294,24401814387388,24401826162191,Data.p0026,true⟩) 4784619811137395159626 4784622340166096866275 24402344397800 24402356176699 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2074 ⟨4782311337844655055214,4782313865710302602294,24401814387388,24401826162191,Data.p0026,true⟩) 4784619811137395159626 4784622340166096866275 24402344397800 24402356176699 = true :=
  finish (i:=2074) mask leaf
end Psi094.Range34.Chunks.C0026
