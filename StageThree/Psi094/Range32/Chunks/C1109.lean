import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1109
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3399483392
theorem step0 : Link 3399483392 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3399483392 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3399483392 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3399483392 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3399483392 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1621 (select marks 3) ⟨3737742179808494061622,3737744102007665665383,24130856373303,24130866292618,p1109,true⟩) 3740047444788443510497 3740049368303283309407 24131534453994 24131544377405 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1621 ⟨3737742179808494061622,3737744102007665665383,24130856373303,24130866292618,p1109,true⟩) 3740047444788443510497 3740049368303283309407 24131534453994 24131544377405 = true :=
  Parallel.done (i:=1621) mask leaf

end Psi094.Range32.Chunks.C1109
