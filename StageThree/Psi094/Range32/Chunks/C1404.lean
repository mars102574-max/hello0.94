import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1404
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4018143232
theorem step0 : Link 4018143232 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4018143232 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4018143232 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4018143232 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4018143232 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1916 (select marks 3) ⟨4417990497768683107103,4417992800258832390365,24314690095431,24314701223066,p1404,true⟩) 4420297757811552687677 4420300062040061181439 24315263801151 24315274932882 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1916 ⟨4417990497768683107103,4417992800258832390365,24314690095431,24314701223066,p1404,true⟩) 4420297757811552687677 4420300062040061181439 24315263801151 24315274932882 = true :=
  Parallel.done (i:=1916) mask leaf

end Psi094.Range32.Chunks.C1404
