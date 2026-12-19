import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1268
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3732930560
theorem step0 : Link 3732930560 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3732930560 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3732930560 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3732930560 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3732930560 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1780 (select marks 3) ⟨4104431065814241892389,4104433184577858023149,24233737432432,24233748003011,p1268,true⟩) 4106738352914151906930 4106740472895381232900 24234354959754 24234365534429 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1780 ⟨4104431065814241892389,4104433184577858023149,24233737432432,24233748003011,p1268,true⟩) 4106738352914151906930 4106740472895381232900 24234354959754 24234365534429 = true :=
  Parallel.done (i:=1780) mask leaf

end Psi094.Range32.Chunks.C1268
