import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0966
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3099590656
theorem step0 : Link 3099590656 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3099590656 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3099590656 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3099590656 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3099590656 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1478 (select marks 3) ⟨3408029778529809845350,3408031538271717017170,24029313047956,24029322381543,p0966,true⟩) 3410326944236943736151 3410328705072271450691 24030056712651 24030066050334 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1478 ⟨3408029778529809845350,3408031538271717017170,24029313047956,24029322381543,p0966,true⟩) 3410326944236943736151 3410328705072271450691 24030056712651 24030066050334 = true :=
  Parallel.done (i:=1478) mask leaf

end Psi094.Range32.Chunks.C0966
