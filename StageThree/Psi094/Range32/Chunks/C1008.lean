import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1008
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3187671040
theorem step0 : Link 3187671040 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3187671040 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3187671040 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3187671040 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3187671040 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1520 (select marks 3) ⟨3504873238217574894566,3504875043920222624487,24060121829591,24060131335210,p1008,true⟩) 3507179663981471625785 3507181470889023014079 24060844952333 24060854462048 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1520 ⟨3504873238217574894566,3504875043920222624487,24060121829591,24060131335210,p1008,true⟩) 3507179663981471625785 3507181470889023014079 24060844952333 24060854462048 = true :=
  Parallel.done (i:=1520) mask leaf

end Psi094.Range32.Chunks.C1008
