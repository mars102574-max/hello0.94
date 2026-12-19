import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1407
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4024434688
theorem step0 : Link 4024434688 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4024434688 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4024434688 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4024434688 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4024434688 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1919 (select marks 3) ⟨4424919067386938057870,4424921374469314369869,24316410315334,24316421455257,p1407,true⟩) 4427218162237461303064 4427220470848246218704 24316983124408 24316994268427 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1919 ⟨4424919067386938057870,4424921374469314369869,24316410315334,24316421455257,p1407,true⟩) 4427218162237461303064 4427220470848246218704 24316983124408 24316994268427 = true :=
  Parallel.done (i:=1919) mask leaf

end Psi094.Range32.Chunks.C1407
