import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1518
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4257218560
theorem step0 : Link 4257218560 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4257218560 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4257218560 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4257218560 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4257218560 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2030 (select marks 3) ⟨4680840102104302329632,4680842572641007008032,24378237318161,24378248912740,p1518,true⟩) 4683146077184727248164 4683148549134011426405 24378778813714 24378790412389 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2030 ⟨4680840102104302329632,4680842572641007008032,24378237318161,24378248912740,p1518,true⟩) 4683146077184727248164 4683148549134011426405 24378778813714 24378790412389 = true :=
  Parallel.done (i:=2030) mask leaf

end Psi094.Range32.Chunks.C1518
