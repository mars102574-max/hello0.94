import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1067
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3311403008
theorem step0 : Link 3311403008 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3311403008 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3311403008 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3311403008 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3311403008 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1579 (select marks 3) ⟨3640897745822308150477,3640899618777174320934,24101992634307,24102002381590,p1067,true⟩) 3643205424286716976163 3643207298420193889011 24102688745708 24102698497087 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1579 ⟨3640897745822308150477,3640899618777174320934,24101992634307,24102002381590,p1067,true⟩) 3643205424286716976163 3643207298420193889011 24102688745708 24102698497087 = true :=
  Parallel.done (i:=1579) mask leaf

end Psi094.Range32.Chunks.C1067
