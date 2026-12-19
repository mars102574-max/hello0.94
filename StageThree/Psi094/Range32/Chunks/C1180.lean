import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1180
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3548381184
theorem step0 : Link 3548381184 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3548381184 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3548381184 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3548381184 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3548381184 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1692 (select marks 3) ⟨3901489862076203429368,3901491870422335807716,24177990090150,24178000300281,p1180,true⟩) 3903798419583334280194 3903800429088330528766 24178639725390 24178649939617 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1692 ⟨3901489862076203429368,3901491870422335807716,24177990090150,24178000300281,p1180,true⟩) 3903798419583334280194 3903800429088330528766 24178639725390 24178649939617 = true :=
  Parallel.done (i:=1692) mask leaf

end Psi094.Range32.Chunks.C1180
