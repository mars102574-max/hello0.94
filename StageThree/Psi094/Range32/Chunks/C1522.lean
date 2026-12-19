import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1522
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4265607168
theorem step0 : Link 4265607168 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4265607168 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4265607168 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4265607168 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4265607168 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2034 (select marks 3) ⟨4690063439920240966663,4690065916676606143229,24380401702110,24380413313073,p1522,true⟩) 4692366340378079688761 4692368818816933823891 24380942133030 24380953748089 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2034 ⟨4690063439920240966663,4690065916676606143229,24380401702110,24380413313073,p1522,true⟩) 4692366340378079688761 4692368818816933823891 24380942133030 24380953748089 = true :=
  Parallel.done (i:=2034) mask leaf

end Psi094.Range32.Chunks.C1522
