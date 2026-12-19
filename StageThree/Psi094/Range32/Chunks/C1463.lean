import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1463
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4141875200
theorem step0 : Link 4141875200 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4141875200 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4141875200 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4141875200 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4141875200 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1975 (select marks 3) ⟨4554039301842642149683,4554041690564825743368,24348036731754,24348048101053,p1463,true⟩) 4556341520118291976786 4556343910204945730398 24348593303186 24348604676581 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1975 ⟨4554039301842642149683,4554041690564825743368,24348036731754,24348048101053,p1463,true⟩) 4556341520118291976786 4556343910204945730398 24348593303186 24348604676581 = true :=
  Parallel.done (i:=1975) mask leaf

end Psi094.Range32.Chunks.C1463
