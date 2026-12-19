import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1299
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3797942272
theorem step0 : Link 3797942272 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3797942272 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3797942272 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3797942272 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3797942272 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1811 (select marks 3) ⟨4175911661479312676397,4175913820756703207090,24252721322160,24252732019715,p1299,true⟩) 4178213624975446669025 4178215785821434761225 24253328281759 24253338983410 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1811 ⟨4175911661479312676397,4175913820756703207090,24252721322160,24252732019715,p1299,true⟩) 4178213624975446669025 4178215785821434761225 24253328281759 24253338983410 = true :=
  Parallel.done (i:=1811) mask leaf

end Psi094.Range32.Chunks.C1299
