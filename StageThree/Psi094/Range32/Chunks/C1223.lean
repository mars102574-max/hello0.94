import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1223
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3638558720
theorem step0 : Link 3638558720 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3638558720 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3638558720 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3638558720 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3638558720 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1735 (select marks 3) ⟨4000642865337526826284,4000644926800838864014,24205583499114,24205593885373,p1223,true⟩) 4002953052198903128584 4002955114988039041790 24206217038454 24206227428809 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1735 ⟨4000642865337526826284,4000644926800838864014,24205583499114,24205593885373,p1223,true⟩) 4002953052198903128584 4002955114988039041790 24206217038454 24206227428809 = true :=
  Parallel.done (i:=1735) mask leaf

end Psi094.Range32.Chunks.C1223
