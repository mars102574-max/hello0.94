import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1346
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3896508416
theorem step0 : Link 3896508416 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3896508416 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3896508416 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3896508416 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3896508416 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1858 (select marks 3) ⟨4284273445297933656887,4284275667460841424371,24280892304171,24280903194238,p1346,true⟩) 4286582792558875168621 4286585015997046023719 24281483914169 24281494808332 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1858 ⟨4284273445297933656887,4284275667460841424371,24280892304171,24280903194238,p1346,true⟩) 4286582792558875168621 4286585015997046023719 24281483914169 24281494808332 = true :=
  Parallel.done (i:=1858) mask leaf

end Psi094.Range32.Chunks.C1346
