import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1047
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3269459968
theorem step0 : Link 3269459968 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3269459968 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3269459968 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3269459968 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3269459968 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1559 (select marks 3) ⟨3594792829981758640364,3594794680333607732962,24087977046795,24087986712158,p1047,true⟩) 3597090880663292797758 3597092732172780180851 24088682085603 24088691755062 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1559 ⟨3594792829981758640364,3594794680333607732962,24087977046795,24087986712158,p1047,true⟩) 3597090880663292797758 3597092732172780180851 24088682085603 24088691755062 = true :=
  Parallel.done (i:=1559) mask leaf

end Psi094.Range32.Chunks.C1047
