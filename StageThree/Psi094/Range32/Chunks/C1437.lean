import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1437
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4087349248
theorem step0 : Link 4087349248 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4087349248 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4087349248 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4087349248 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4087349248 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1949 (select marks 3) ⟨4494077959803247629482,4494080311870503452614,24333466090950,24333477353753,p1437,true⟩) 4496375649634627232420 4496378002817562153810 24334030085273 24334041352172 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1949 ⟨4494077959803247629482,4494080311870503452614,24333466090950,24333477353753,p1437,true⟩) 4496375649634627232420 4496378002817562153810 24334030085273 24334041352172 = true :=
  Parallel.done (i:=1949) mask leaf

end Psi094.Range32.Chunks.C1437
