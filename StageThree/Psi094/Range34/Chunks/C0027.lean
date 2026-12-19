import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0027
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4351590400
theorem step0 : Link 4351590400 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4351590400 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4351590400 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4351590400 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4351590400 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2075 (select marks 3) ⟨4784619811137395159626,4784622340166096866275,24402344397800,24402356176699,Data.p0027,true⟩) 4786924454561156517837 4786926984751333274236 24402874152845 24402885935840 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2075 ⟨4784619811137395159626,4784622340166096866275,24402344397800,24402356176699,Data.p0027,true⟩) 4786924454561156517837 4786926984751333274236 24402874152845 24402885935840 = true :=
  finish (i:=2075) mask leaf
end Psi094.Range34.Chunks.C0027
