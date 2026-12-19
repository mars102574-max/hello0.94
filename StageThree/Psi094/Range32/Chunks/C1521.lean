import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1521
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4263510016
theorem step0 : Link 4263510016 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4263510016 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4263510016 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4263510016 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4263510016 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2033 (select marks 3) ⟨4687757238117767523730,4687759713458723287710,24379861005425,24379872612292,p1521,true⟩) 4690063439920240966663 4690065916676606143229 24380401702110 24380413313073 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2033 ⟨4687757238117767523730,4687759713458723287710,24379861005425,24379872612292,p1521,true⟩) 4690063439920240966663 4690065916676606143229 24380401702110 24380413313073 = true :=
  Parallel.done (i:=2033) mask leaf

end Psi094.Range32.Chunks.C1521
