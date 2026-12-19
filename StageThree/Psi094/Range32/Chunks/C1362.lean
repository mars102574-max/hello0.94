import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1362
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3930062848
theorem step0 : Link 3930062848 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3930062848 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3930062848 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3930062848 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3930062848 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1874 (select marks 3) ⟨4321156571527680035298,4321158815849792066760,24290320075870,24290331031473,p1362,true⟩) 4323462078517298175902 4323464324125200686686 24290906636095 24290917595794 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1874 ⟨4321156571527680035298,4321158815849792066760,24290320075870,24290331031473,p1362,true⟩) 4323462078517298175902 4323464324125200686686 24290906636095 24290917595794 = true :=
  Parallel.done (i:=1874) mask leaf

end Psi094.Range32.Chunks.C1362
