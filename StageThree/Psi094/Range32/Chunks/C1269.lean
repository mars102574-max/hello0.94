import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1269
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3735027712
theorem step0 : Link 3735027712 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3735027712 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3735027712 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3735027712 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3735027712 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1781 (select marks 3) ⟨4106738352914151906930,4106740472895381232900,24234354959754,24234365534429,p1269,true⟩) 4109045444247020291952 4109047565600825512394 24234972140444 24234982719215 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1781 ⟨4106738352914151906930,4106740472895381232900,24234354959754,24234365534429,p1269,true⟩) 4109045444247020291952 4109047565600825512394 24234972140444 24234982719215 = true :=
  Parallel.done (i:=1781) mask leaf

end Psi094.Range32.Chunks.C1269
