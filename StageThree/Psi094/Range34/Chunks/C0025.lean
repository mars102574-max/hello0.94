import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0025
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4347396096
theorem step0 : Link 4347396096 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4347396096 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4347396096 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4347396096 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4347396096 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2073 (select marks 3) ⟨4780001633597700185151,4780004160299993570535,24401284121366,24401295892073,Data.p0025,true⟩) 4782311337844655055214 4782313865710302602294 24401814387388 24401826162191 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2073 ⟨4780001633597700185151,4780004160299993570535,24401284121366,24401295892073,Data.p0025,true⟩) 4782311337844655055214 4782313865710302602294 24401814387388 24401826162191 = true :=
  finish (i:=2073) mask leaf
end Psi094.Range34.Chunks.C0025
