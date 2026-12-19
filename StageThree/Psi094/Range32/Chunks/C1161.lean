import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1161
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3508535296
theorem step0 : Link 3508535296 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3508535296 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3508535296 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3508535296 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3508535296 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1673 (select marks 3) ⟨3857671243286593069674,3857673228060659822541,24165573527198,24165583659505,p1161,true⟩) 3859978615520892234359 3859980601674992847984 24166230538073 24166240674476 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1673 ⟨3857671243286593069674,3857673228060659822541,24165573527198,24165583659505,p1161,true⟩) 3859978615520892234359 3859980601674992847984 24166230538073 24166240674476 = true :=
  Parallel.done (i:=1673) mask leaf

end Psi094.Range32.Chunks.C1161
