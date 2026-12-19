import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1102
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3384803328
theorem step0 : Link 3384803328 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3384803328 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3384803328 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3384803328 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3384803328 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1614 (select marks 3) ⟨3721596766003105831547,3721598680029596031784,24126098063110,24126107953753,p1102,true⟩) 3723905038795253013075 3723906954031029586992 24126779083775 24126788978514 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1614 ⟨3721596766003105831547,3721598680029596031784,24126098063110,24126107953753,p1102,true⟩) 3723905038795253013075 3723906954031029586992 24126779083775 24126788978514 = true :=
  Parallel.done (i:=1614) mask leaf

end Psi094.Range32.Chunks.C1102
