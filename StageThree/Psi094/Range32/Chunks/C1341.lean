import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1341
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3886022656
theorem step0 : Link 3886022656 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3886022656 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3886022656 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3886022656 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3886022656 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1853 (select marks 3) ⟨4272754625518868336852,4272756841328992604004,24277929469810,24277940339397,p1341,true⟩) 4275059065972653154387 4275061283234774190121 24278522675745 24278533549428 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1853 ⟨4272754625518868336852,4272756841328992604004,24277929469810,24277940339397,p1341,true⟩) 4275059065972653154387 4275061283234774190121 24278522675745 24278533549428 = true :=
  Parallel.done (i:=1853) mask leaf

end Psi094.Range32.Chunks.C1341
