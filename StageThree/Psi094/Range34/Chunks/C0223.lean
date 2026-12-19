import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0223
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4762632192
theorem step0 : Link 4762632192 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4762632192 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4762632192 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4762632192 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4762632192 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2271 (select marks 3) ⟨5236593967470115437911,5236596730973346765362,24501584858712,24501597440427,Data.p0223,true⟩) 5238896857383030780764 5238899622113415085874 24502068902766 24502081488577 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2271 ⟨5236593967470115437911,5236596730973346765362,24501584858712,24501597440427,Data.p0223,true⟩) 5238896857383030780764 5238899622113415085874 24502068902766 24502081488577 = true :=
  finish (i:=2271) mask leaf
end Psi094.Range34.Chunks.C0223
