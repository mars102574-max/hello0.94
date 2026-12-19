import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0152
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4613734400
theorem step0 : Link 4613734400 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4613734400 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4613734400 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4613734400 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4613734400 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2200 (select marks 3) ⟨5072850375780962412111,5072853052814078774736,24466661351907,24466673642806,Data.p0152,true⟩) 5075152712136664977165 5075155390372440719372 24467161013921 24467173308916 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2200 ⟨5072850375780962412111,5072853052814078774736,24466661351907,24466673642806,Data.p0152,true⟩) 5075152712136664977165 5075155390372440719372 24467161013921 24467173308916 = true :=
  finish (i:=2200) mask leaf
end Psi094.Range34.Chunks.C0152
