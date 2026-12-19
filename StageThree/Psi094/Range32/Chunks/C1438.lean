import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1438
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4089446400
theorem step0 : Link 4089446400 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4089446400 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4089446400 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4089446400 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4089446400 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1950 (select marks 3) ⟨4496375649634627232420,4496378002817562153810,24334030085273,24334041352172,p1438,true⟩) 4498686910238522361774 4498689264769427865954 24334593790442 24334605061437 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1950 ⟨4496375649634627232420,4496378002817562153810,24334030085273,24334041352172,p1438,true⟩) 4498686910238522361774 4498689264769427865954 24334593790442 24334605061437 = true :=
  Parallel.done (i:=1950) mask leaf

end Psi094.Range32.Chunks.C1438
