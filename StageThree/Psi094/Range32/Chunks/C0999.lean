import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0999
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3168796672
theorem step0 : Link 3168796672 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3168796672 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3168796672 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3168796672 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3168796672 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1511 (select marks 3) ⟨3484125968621101500153,3484127764482173219865,24053592234080,24053601702835,p0999,true⟩) 3486430878770251445150 3486432675680002023583 24054319662565 24054329135416 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1511 ⟨3484125968621101500153,3484127764482173219865,24053592234080,24053601702835,p0999,true⟩) 3486430878770251445150 3486432675680002023583 24054319662565 24054329135416 = true :=
  Parallel.done (i:=1511) mask leaf

end Psi094.Range32.Chunks.C0999
