import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1065
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3307208704
theorem step0 : Link 3307208704 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3307208704 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3307208704 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3307208704 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3307208704 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1577 (select marks 3) ⟨3636295097461627051386,3636296968246678570679,24100599087948,24100608827039,p1065,true⟩) 3638597412707541808615 3638599284488166716336 24101296081905 24101305825092 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1577 ⟨3636295097461627051386,3636296968246678570679,24100599087948,24100608827039,p1065,true⟩) 3638597412707541808615 3638599284488166716336 24101296081905 24101305825092 = true :=
  Parallel.done (i:=1577) mask leaf

end Psi094.Range32.Chunks.C1065
