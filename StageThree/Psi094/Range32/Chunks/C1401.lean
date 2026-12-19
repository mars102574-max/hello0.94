import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1401
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4011851776
theorem step0 : Link 4011851776 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4011851776 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4011851776 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4011851776 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4011851776 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1913 (select marks 3) ⟨4411084313226313458133,4411086611353963675742,24312967179934,24312978295281,p1401,true⟩) 4413383933590063205962 4413386233239386432243 24313541785123 24313552904566 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1913 ⟨4411084313226313458133,4411086611353963675742,24312967179934,24312978295281,p1401,true⟩) 4413383933590063205962 4413386233239386432243 24313541785123 24313552904566 = true :=
  Parallel.done (i:=1913) mask leaf

end Psi094.Range32.Chunks.C1401
