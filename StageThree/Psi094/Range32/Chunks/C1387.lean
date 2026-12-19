import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1387
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3982491648
theorem step0 : Link 3982491648 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3982491648 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3982491648 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3982491648 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3982491648 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1899 (select marks 3) ⟨4378808395540399440994,4378810674501326356900,24304891016434,24304902074437,p1387,true⟩) 4381115503910910090657 4381117784177493144625 24305469856692 24305480918791 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1899 ⟨4378808395540399440994,4378810674501326356900,24304891016434,24304902074437,p1387,true⟩) 4381115503910910090657 4381117784177493144625 24305469856692 24305480918791 = true :=
  Parallel.done (i:=1899) mask leaf

end Psi094.Range32.Chunks.C1387
