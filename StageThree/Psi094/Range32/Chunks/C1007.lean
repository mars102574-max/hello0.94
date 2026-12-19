import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1007
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3185573888
theorem step0 : Link 3185573888 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3185573888 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3185573888 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3185573888 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3185573888 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1519 (select marks 3) ⟨3502567302753496378253,3502569107327654092452,24059398230955,24059407732478,p1007,true⟩) 3504873238217574894566 3504875043920222624487 24060121829591 24060131335210 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1519 ⟨3502567302753496378253,3502569107327654092452,24059398230955,24059407732478,p1007,true⟩) 3504873238217574894566 3504875043920222624487 24060121829591 24060131335210 = true :=
  Parallel.done (i:=1519) mask leaf

end Psi094.Range32.Chunks.C1007
