import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1195
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3579838464
theorem step0 : Link 3579838464 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3579838464 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3579838464 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3579838464 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3579838464 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1707 (select marks 3) ⟨3936074258438766377726,3936076285343360736575,24187694544964,24187704816535,p1195,true⟩) 3938389450581373975101 3938391478657437520085 24188338473280 24188348748947 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1707 ⟨3936074258438766377726,3936076285343360736575,24187694544964,24187704816535,p1195,true⟩) 3938389450581373975101 3938391478657437520085 24188338473280 24188348748947 = true :=
  Parallel.done (i:=1707) mask leaf

end Psi094.Range32.Chunks.C1195
