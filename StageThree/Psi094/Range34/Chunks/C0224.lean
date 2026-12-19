import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0224
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4764729344
theorem step0 : Link 4764729344 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4764729344 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4764729344 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4764729344 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4764729344 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2272 (select marks 3) ⟨5238896857383030780764,5238899622113415085874,24502068902766,24502081488577,Data.p0224,true⟩) 5241196693323441727227 5241199459279688703980 24502552733816 24502565323723 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2272 ⟨5238896857383030780764,5238899622113415085874,24502068902766,24502081488577,Data.p0224,true⟩) 5241196693323441727227 5241199459279688703980 24502552733816 24502565323723 = true :=
  finish (i:=2272) mask leaf
end Psi094.Range34.Chunks.C0224
