import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0969
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3105882112
theorem step0 : Link 3105882112 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3105882112 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3105882112 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3105882112 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3105882112 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1481 (select marks 3) ⟨3414931757912401926138,3414933520950027747554,24031542534769,24031551880644,p0969,true⟩) 3417242077850814446851 3417243841923092183388 24032284693555 24032294043526 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1481 ⟨3414931757912401926138,3414933520950027747554,24031542534769,24031551880644,p0969,true⟩) 3417242077850814446851 3417243841923092183388 24032284693555 24032294043526 = true :=
  Parallel.done (i:=1481) mask leaf

end Psi094.Range32.Chunks.C0969
