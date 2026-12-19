import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0226
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4768923648
theorem step0 : Link 4768923648 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4768923648 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4768923648 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4768923648 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4768923648 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2274 (select marks 3) ⟨5243503827420217640836,5243506594606567278188,24503036352054,24503048946057,Data.p0226,true⟩) 5245806645479264990527 5245809413893748984855 24503519757662 24503532355761 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2274 ⟨5243503827420217640836,5243506594606567278188,24503036352054,24503048946057,Data.p0226,true⟩) 5245806645479264990527 5245809413893748984855 24503519757662 24503532355761 = true :=
  finish (i:=2274) mask leaf
end Psi094.Range34.Chunks.C0226
