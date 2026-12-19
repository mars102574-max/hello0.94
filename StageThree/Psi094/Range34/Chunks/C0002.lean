import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0002
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4299161600
theorem step0 : Link 4299161600 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4299161600 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4299161600 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4299161600 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4299161600 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2050 (select marks 3) ⟨4726967458929513480021,4726969958979978271364,24389016881787,24389028558286,Data.p0002,true⟩) 4729273295086064651147 4729275796290149463113 24389553095731 24389564776326 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2050 ⟨4726967458929513480021,4726969958979978271364,24389016881787,24389028558286,Data.p0002,true⟩) 4729273295086064651147 4729275796290149463113 24389553095731 24389564776326 = true :=
  finish (i:=2050) mask leaf
end Psi094.Range34.Chunks.C0002
