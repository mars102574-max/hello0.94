import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1178
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3544186880
theorem step0 : Link 3544186880 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3544186880 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3544186880 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3544186880 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3544186880 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1690 (select marks 3) ⟨3896874021286882058937,3896876027072223394589,24176689667032,24176699868971,p1178,true⟩) 3899180858938858090702 3899182865880866843671 24177340070848 24177350276883 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1690 ⟨3896874021286882058937,3896876027072223394589,24176689667032,24176699868971,p1178,true⟩) 3899180858938858090702 3899182865880866843671 24177340070848 24177350276883 = true :=
  Parallel.done (i:=1690) mask leaf

end Psi094.Range32.Chunks.C1178
