import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1147
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3479175168
theorem step0 : Link 3479175168 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3479175168 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3479175168 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3479175168 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3479175168 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1659 (select marks 3) ⟨3825374757375540847041,3825376724554226538055,24156333912468,24156343987431,p1147,true⟩) 3827688844950438741048 3827690813382001475675 24156996466089 24157006545148 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1659 ⟨3825374757375540847041,3825376724554226538055,24156333912468,24156343987431,p1147,true⟩) 3827688844950438741048 3827690813382001475675 24156996466089 24157006545148 = true :=
  Parallel.done (i:=1659) mask leaf

end Psi094.Range32.Chunks.C1147
