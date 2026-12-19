import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0121
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4548722688
theorem step0 : Link 4548722688 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4548722688 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4548722688 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4548722688 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4548722688 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2169 (select marks 3) ⟨5001371455735986857498,5001374095517579075357,24451058116972,24451070280895,Data.p0121,true⟩) 5003665510296804064701 5003668151306379512714 24451564918697 24451577086716 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2169 ⟨5001371455735986857498,5001374095517579075357,24451058116972,24451070280895,Data.p0121,true⟩) 5003665510296804064701 5003668151306379512714 24451564918697 24451577086716 = true :=
  finish (i:=2169) mask leaf
end Psi094.Range34.Chunks.C0121
