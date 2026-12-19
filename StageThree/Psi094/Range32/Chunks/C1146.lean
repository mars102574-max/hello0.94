import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1146
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3477078016
theorem step0 : Link 3477078016 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3477078016 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3477078016 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3477078016 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3477078016 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1658 (select marks 3) ⟨3823071603435014438912,3823073569366723521467,24155670959355,24155681030222,p1146,true⟩) 3825374757375540847041 3825376724554226538055 24156333912468 24156343987431 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1658 ⟨3823071603435014438912,3823073569366723521467,24155670959355,24155681030222,p1146,true⟩) 3825374757375540847041 3825376724554226538055 24156333912468 24156343987431 = true :=
  Parallel.done (i:=1658) mask leaf

end Psi094.Range32.Chunks.C1146
