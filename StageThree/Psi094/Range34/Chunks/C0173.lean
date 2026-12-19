import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0173
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4657774592
theorem step0 : Link 4657774592 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4657774592 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4657774592 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4657774592 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4657774592 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2221 (select marks 3) ⟨5121271161726492332116,5121273864210760013093,24477106863836,24477119240751,Data.p0173,true⟩) 5123574639855308484951 5123577343549996955311 24477601802482 24477614183493 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2221 ⟨5121271161726492332116,5121273864210760013093,24477106863836,24477119240751,Data.p0173,true⟩) 5123574639855308484951 5123577343549996955311 24477601802482 24477614183493 = true :=
  finish (i:=2221) mask leaf
end Psi094.Range34.Chunks.C0173
