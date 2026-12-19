import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0056
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4412407808
theorem step0 : Link 4412407808 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4412407808 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4412407808 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4412407808 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4412407808 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2104 (select marks 3) ⟨4851503600507068013732,4851506163415975005481,24417604604235,24417616501918,Data.p0056,true⟩) 4853812053374779722064 4853814617456910785275 24418127059221 24418138961000 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2104 ⟨4851503600507068013732,4851506163415975005481,24417604604235,24417616501918,Data.p0056,true⟩) 4853812053374779722064 4853814617456910785275 24418127059221 24418138961000 = true :=
  finish (i:=2104) mask leaf
end Psi094.Range34.Chunks.C0056
