import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1373
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3953131520
theorem step0 : Link 3953131520 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3953131520 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3953131520 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3953131520 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3953131520 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1885 (select marks 3) ⟨4346530882925064143508,4346533142242222168354,24296755091906,24296766092565,p1373,true⟩) 4348839126592154798940 4348841387008681239782 24297338230124 24297349234879 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1885 ⟨4346530882925064143508,4346533142242222168354,24296755091906,24296766092565,p1373,true⟩) 4348839126592154798940 4348841387008681239782 24297338230124 24297349234879 = true :=
  Parallel.done (i:=1885) mask leaf

end Psi094.Range32.Chunks.C1373
