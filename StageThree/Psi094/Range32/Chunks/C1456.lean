import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1456
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4127195136
theorem step0 : Link 4127195136 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4127195136 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4127195136 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4127195136 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4127195136 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1968 (select marks 3) ⟨4537901427533323802050,4537903806481852650418,24344132823021,24344144163648,p1456,true⟩) 4540206648588572901810 4540209028662813237236 24344691373635 24344702718358 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1968 ⟨4537901427533323802050,4537903806481852650418,24344132823021,24344144163648,p1456,true⟩) 4540206648588572901810 4540209028662813237236 24344691373635 24344702718358 = true :=
  Parallel.done (i:=1968) mask leaf

end Psi094.Range32.Chunks.C1456
