import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1162
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3510632448
theorem step0 : Link 3510632448 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3510632448 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3510632448 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3510632448 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3510632448 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1674 (select marks 3) ⟨3859978615520892234359,3859980601674992847984,24166230538073,24166240674476,p1162,true⟩) 3862288201385080281130 3862290188686872893805 24166887156582 24166897297081 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1674 ⟨3859978615520892234359,3859980601674992847984,24166230538073,24166240674476,p1162,true⟩) 3862288201385080281130 3862290188686872893805 24166887156582 24166897297081 = true :=
  Parallel.done (i:=1674) mask leaf

end Psi094.Range32.Chunks.C1162
