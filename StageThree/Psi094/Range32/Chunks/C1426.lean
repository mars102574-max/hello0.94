import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1426
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4064280576
theorem step0 : Link 4064280576 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4064280576 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4064280576 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4064280576 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4064280576 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1938 (select marks 3) ⟨4468727873194505901167,4468730209170805408242,24327242983930,24327254201677,p1426,true⟩) 4471033331986231457481 4471035669298274996138 24327810178653 24327821400496 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1938 ⟨4468727873194505901167,4468730209170805408242,24327242983930,24327254201677,p1426,true⟩) 4471033331986231457481 4471035669298274996138 24327810178653 24327821400496 = true :=
  Parallel.done (i:=1938) mask leaf

end Psi094.Range32.Chunks.C1426
