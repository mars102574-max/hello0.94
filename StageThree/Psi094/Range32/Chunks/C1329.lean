import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1329
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3860856832
theorem step0 : Link 3860856832 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3860856832 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3860856832 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3860856832 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3860856832 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1841 (select marks 3) ⟨4245072938503193858146,4245075138026367763560,24270785922052,24270796742487,p1329,true⟩) 4247384941106466796083 4247387142248461056404 24271382993587 24271393818118 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1841 ⟨4245072938503193858146,4245075138026367763560,24270785922052,24270796742487,p1329,true⟩) 4247384941106466796083 4247387142248461056404 24271382993587 24271393818118 = true :=
  Parallel.done (i:=1841) mask leaf

end Psi094.Range32.Chunks.C1329
