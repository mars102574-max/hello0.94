import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1517
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4255121408
theorem step0 : Link 4255121408 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4255121408 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4255121408 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4255121408 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4255121408 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2029 (select marks 3) ⟨4678538956284000838457,4678541425411452456749,24377695555796,24377707146279,p1517,true⟩) 4680840102104302329632 4680842572641007008032 24378237318161 24378248912740 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2029 ⟨4678538956284000838457,4678541425411452456749,24377695555796,24377707146279,p1517,true⟩) 4680840102104302329632 4680842572641007008032 24378237318161 24378248912740 = true :=
  Parallel.done (i:=2029) mask leaf

end Psi094.Range32.Chunks.C1517
