import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0153
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4615831552
theorem step0 : Link 4615831552 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4615831552 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4615831552 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4615831552 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4615831552 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2201 (select marks 3) ⟨5075152712136664977165,5075155390372440719372,24467161013921,24467173308916,Data.p0153,true⟩) 5077458019349501699039 5077460698789846836070 24467660448967 24467672748058 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2201 ⟨5075152712136664977165,5075155390372440719372,24467161013921,24467173308916,Data.p0153,true⟩) 5077458019349501699039 5077460698789846836070 24467660448967 24467672748058 = true :=
  finish (i:=2201) mask leaf
end Psi094.Range34.Chunks.C0153
