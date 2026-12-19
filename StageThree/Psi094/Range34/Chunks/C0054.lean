import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0054
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4408213504
theorem step0 : Link 4408213504 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4408213504 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4408213504 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4408213504 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4408213504 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2102 (select marks 3) ⟨4846887917402216616195,4846890477966314444604,24416558948905,24416570838396,Data.p0054,true⟩) 4849193951822604055734 4849196513558019034421 24417081900876 24417093794463 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2102 ⟨4846887917402216616195,4846890477966314444604,24416558948905,24416570838396,Data.p0054,true⟩) 4849193951822604055734 4849196513558019034421 24417081900876 24417093794463 = true :=
  finish (i:=2102) mask leaf
end Psi094.Range34.Chunks.C0054
