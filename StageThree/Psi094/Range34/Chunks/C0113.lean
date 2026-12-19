import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0113
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4531945472
theorem step0 : Link 4531945472 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4531945472 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4531945472 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4531945472 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4531945472 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2161 (select marks 3) ⟨4982921535238796920273,4982924165479331287435,24446995271399,24447007402554,Data.p0113,true⟩) 4985224246129169783125 4985226877559332926969 24447503948876 24447516084127 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2161 ⟨4982921535238796920273,4982924165479331287435,24446995271399,24447007402554,Data.p0113,true⟩) 4985224246129169783125 4985226877559332926969 24447503948876 24447516084127 = true :=
  finish (i:=2161) mask leaf
end Psi094.Range34.Chunks.C0113
