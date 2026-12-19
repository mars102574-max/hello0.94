import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1328
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3858759680
theorem step0 : Link 3858759680 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3858759680 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3858759680 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3858759680 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3858759680 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1840 (select marks 3) ⟨4242765798431047465654,4242767996339033286276,24270188526108,24270199342447,p1328,true⟩) 4245072938503193858146 4245075138026367763560 24270785922052 24270796742487 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1840 ⟨4242765798431047465654,4242767996339033286276,24270188526108,24270199342447,p1328,true⟩) 4245072938503193858146 4245075138026367763560 24270785922052 24270796742487 = true :=
  Parallel.done (i:=1840) mask leaf

end Psi094.Range32.Chunks.C1328
