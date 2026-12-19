import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1409
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4028628992
theorem step0 : Link 4028628992 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4028628992 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4028628992 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4028628992 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4028628992 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1921 (select marks 3) ⟨4429521858542902903463,4429524168685967468360,24317555635220,24317566783335,p1409,true⟩) 4431828186748995496966 4431830498426769549214 24318127848083 24318139000294 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1921 ⟨4429521858542902903463,4429524168685967468360,24317555635220,24317566783335,p1409,true⟩) 4431828186748995496966 4431830498426769549214 24318127848083 24318139000294 = true :=
  Parallel.done (i:=1921) mask leaf

end Psi094.Range32.Chunks.C1409
