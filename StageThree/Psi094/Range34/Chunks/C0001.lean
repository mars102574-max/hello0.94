import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0001
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4297064448
theorem step0 : Link 4297064448 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4297064448 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4297064448 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4297064448 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4297064448 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2049 (select marks 3) ⟨4724658283447257866166,4724660782342770175491,24388480406245,24388492078648,Data.p0001,true⟩) 4726967458929513480021 4726969958979978271364 24389016881787 24389028558286 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2049 ⟨4724658283447257866166,4724660782342770175491,24388480406245,24388492078648,Data.p0001,true⟩) 4726967458929513480021 4726969958979978271364 24389016881787 24389028558286 = true :=
  finish (i:=2049) mask leaf
end Psi094.Range34.Chunks.C0001
