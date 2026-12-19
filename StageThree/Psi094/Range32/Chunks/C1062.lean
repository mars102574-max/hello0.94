import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1062
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3300917248
theorem step0 : Link 3300917248 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3300917248 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3300917248 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3300917248 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3300917248 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1574 (select marks 3) ⟨3629367805820344560246,3629369673155477565118,24098505451134,24098515177937,p1062,true⟩) 3631673640316086482582 3631675508836335205820 24099203773125 24099213504024 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1574 ⟨3629367805820344560246,3629369673155477565118,24098505451134,24098515177937,p1062,true⟩) 3631673640316086482582 3631675508836335205820 24099203773125 24099213504024 = true :=
  Parallel.done (i:=1574) mask leaf

end Psi094.Range32.Chunks.C1062
