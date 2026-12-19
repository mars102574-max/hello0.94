import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1400
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4009754624
theorem step0 : Link 4009754624 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4009754624 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4009754624 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4009754624 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4009754624 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1912 (select marks 3) ⟨4408781246147645672874,4408783542753173222987,24312392274294,24312403385545,p1400,true⟩) 4411084313226313458133 4411086611353963675742 24312967179934 24312978295281 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1912 ⟨4408781246147645672874,4408783542753173222987,24312392274294,24312403385545,p1400,true⟩) 4411084313226313458133 4411086611353963675742 24312967179934 24312978295281 = true :=
  Parallel.done (i:=1912) mask leaf

end Psi094.Range32.Chunks.C1400
