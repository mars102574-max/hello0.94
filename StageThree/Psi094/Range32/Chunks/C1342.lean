import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1342
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3888119808
theorem step0 : Link 3888119808 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3888119808 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3888119808 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3888119808 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3888119808 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1854 (select marks 3) ⟨4275059065972653154387,4275061283234774190121,24278522675745,24278533549428,p1342,true⟩) 4277365748001627854074 4277367966352039285906 24279115561805 24279126439584 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1854 ⟨4275059065972653154387,4275061283234774190121,24278522675745,24278533549428,p1342,true⟩) 4277365748001627854074 4277367966352039285906 24279115561805 24279126439584 = true :=
  Parallel.done (i:=1854) mask leaf

end Psi094.Range32.Chunks.C1342
