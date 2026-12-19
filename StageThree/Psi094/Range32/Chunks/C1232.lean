import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1232
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3657433088
theorem step0 : Link 3657433088 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3657433088 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3657433088 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3657433088 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3657433088 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1744 (select marks 3) ⟨4021404182207078311302,4021406254788864221022,24211272254165,24211282677288,p1232,true⟩) 4023708992063527379712 4023711065837191438430 24211902525015 24211912952234 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1744 ⟨4021404182207078311302,4021406254788864221022,24211272254165,24211282677288,p1232,true⟩) 4023708992063527379712 4023711065837191438430 24211902525015 24211912952234 = true :=
  Parallel.done (i:=1744) mask leaf

end Psi094.Range32.Chunks.C1232
