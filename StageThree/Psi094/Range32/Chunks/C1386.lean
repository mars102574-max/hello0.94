import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1386
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3980394496
theorem step0 : Link 3980394496 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3980394496 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3980394496 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3980394496 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3980394496 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1898 (select marks 3) ⟨4376502205050764627750,4376504482505349902453,24304311871278,24304322925185,p1386,true⟩) 4378808395540399440994 4378810674501326356900 24304891016434 24304902074437 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1898 ⟨4376502205050764627750,4376504482505349902453,24304311871278,24304322925185,p1386,true⟩) 4378808395540399440994 4378810674501326356900 24304891016434 24304902074437 = true :=
  Parallel.done (i:=1898) mask leaf

end Psi094.Range32.Chunks.C1386
