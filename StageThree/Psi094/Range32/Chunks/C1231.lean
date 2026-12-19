import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1231
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3655335936
theorem step0 : Link 3655335936 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3655335936 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3655335936 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3655335936 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3655335936 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1743 (select marks 3) ⟨4019102277137935412945,4019104348670363573187,24210641621817,24210652040844,p1231,true⟩) 4021404182207078311302 4021406254788864221022 24211272254165 24211282677288 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1743 ⟨4019102277137935412945,4019104348670363573187,24210641621817,24210652040844,p1231,true⟩) 4021404182207078311302 4021406254788864221022 24211272254165 24211282677288 = true :=
  Parallel.done (i:=1743) mask leaf

end Psi094.Range32.Chunks.C1231
