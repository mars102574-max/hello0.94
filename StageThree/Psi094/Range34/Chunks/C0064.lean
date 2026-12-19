import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0064
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4429185024
theorem step0 : Link 4429185024 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4429185024 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4429185024 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4429185024 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4429185024 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2112 (select marks 3) ⟨4869950455970552362503,4869953028264160086752,24421777309380,24421789239831,Data.p0064,true⟩) 4872255029290098835862 4872257602757668073465 24422297785828 24422309720375 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2112 ⟨4869950455970552362503,4869953028264160086752,24421777309380,24421789239831,Data.p0064,true⟩) 4872255029290098835862 4872257602757668073465 24422297785828 24422309720375 = true :=
  finish (i:=2112) mask leaf
end Psi094.Range34.Chunks.C0064
