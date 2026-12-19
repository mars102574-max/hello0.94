import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1210
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3611295744
theorem step0 : Link 3611295744 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3611295744 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3611295744 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3611295744 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3611295744 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1722 (select marks 3) ⟨3970654094885844745205,3970656140043388231386,24197314094956,24197324427967,p1210,true⟩) 3972959270054094738505 3972961316654944071518 24197952415745 24197962752852 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1722 ⟨3970654094885844745205,3970656140043388231386,24197314094956,24197324427967,p1210,true⟩) 3972959270054094738505 3972961316654944071518 24197952415745 24197962752852 = true :=
  Parallel.done (i:=1722) mask leaf

end Psi094.Range32.Chunks.C1210
