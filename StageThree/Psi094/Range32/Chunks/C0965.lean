import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0965
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3097493504
theorem step0 : Link 3097493504 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3097493504 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3097493504 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3097493504 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3097493504 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1477 (select marks 3) ⟨3405725403166685193472,3405727161681849918247,24028568879935,24028578209426,p0965,true⟩) 3408029778529809845350 3408031538271717017170 24029313047956 24029322381543 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1477 ⟨3405725403166685193472,3405727161681849918247,24028568879935,24028578209426,p0965,true⟩) 3408029778529809845350 3408031538271717017170 24029313047956 24029322381543 = true :=
  Parallel.done (i:=1477) mask leaf

end Psi094.Range32.Chunks.C0965
