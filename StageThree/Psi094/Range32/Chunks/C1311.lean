import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1311
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3823108096
theorem step0 : Link 3823108096 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3823108096 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3823108096 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3823108096 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3823108096 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1823 (select marks 3) ⟨4203587944188530386445,4203590119383732235346,24259982816510,24259993563217,p1311,true⟩) 4205892428428310120898 4205894605041078031193 24260585781843 24260596532646 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1823 ⟨4203587944188530386445,4203590119383732235346,24259982816510,24259993563217,p1311,true⟩) 4205892428428310120898 4205894605041078031193 24260585781843 24260596532646 = true :=
  Parallel.done (i:=1823) mask leaf

end Psi094.Range32.Chunks.C1311
