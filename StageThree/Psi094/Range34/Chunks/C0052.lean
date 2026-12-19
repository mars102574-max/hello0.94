import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0052
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4404019200
theorem step0 : Link 4404019200 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4404019200 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4404019200 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4404019200 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4404019200 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2100 (select marks 3) ⟨4842273860427160803840,4842276418648637781511,24415512298177,24415524179476,Data.p0052,true⟩) 4844579417519790621438 4844581976911658266701 24416035748082 24416047633477 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2100 ⟨4842273860427160803840,4842276418648637781511,24415512298177,24415524179476,Data.p0052,true⟩) 4844579417519790621438 4844581976911658266701 24416035748082 24416047633477 = true :=
  finish (i:=2100) mask leaf
end Psi094.Range34.Chunks.C0052
