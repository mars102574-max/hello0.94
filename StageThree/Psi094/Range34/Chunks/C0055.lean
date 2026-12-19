import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0055
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4410310656
theorem step0 : Link 4410310656 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4410310656 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4410310656 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4410310656 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4410310656 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2103 (select marks 3) ⟨4849193951822604055734,4849196513558019034421,24417081900876,24417093794463,Data.p0055,true⟩) 4851503600507068013732 4851506163415975005481 24417604604235 24417616501918 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2103 ⟨4849193951822604055734,4849196513558019034421,24417081900876,24417093794463,Data.p0055,true⟩) 4851503600507068013732 4851506163415975005481 24417604604235 24417616501918 = true :=
  finish (i:=2103) mask leaf
end Psi094.Range34.Chunks.C0055
