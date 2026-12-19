import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0154
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4617928704
theorem step0 : Link 4617928704 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4617928704 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4617928704 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4617928704 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4617928704 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2202 (select marks 3) ⟨5077458019349501699039,5077460698789846836070,24467660448967,24467672748058,Data.p0154,true⟩) 5079765379963018037666 5079768060609334447739 24468159657256 24468171960443 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2202 ⟨5077458019349501699039,5077460698789846836070,24467660448967,24467672748058,Data.p0154,true⟩) 5079765379963018037666 5079768060609334447739 24468159657256 24468171960443 = true :=
  finish (i:=2202) mask leaf
end Psi094.Range34.Chunks.C0154
