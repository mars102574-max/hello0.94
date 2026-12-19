import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0973
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3114270720
theorem step0 : Link 3114270720 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3114270720 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3114270720 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3114270720 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3114270720 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1485 (select marks 3) ⟨3424156846267851090000,3424158613507938595111,24034508168912,24034517531171,p0973,true⟩) 3426466561854955217681 3426468330400753177570 24035248329282 24035257695637 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1485 ⟨3424156846267851090000,3424158613507938595111,24034508168912,24034517531171,p0973,true⟩) 3426466561854955217681 3426468330400753177570 24035248329282 24035257695637 = true :=
  Parallel.done (i:=1485) mask leaf

end Psi094.Range32.Chunks.C0973
