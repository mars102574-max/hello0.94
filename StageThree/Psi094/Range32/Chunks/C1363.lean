import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1363
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3932160000
theorem step0 : Link 3932160000 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3932160000 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3932160000 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3932160000 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3932160000 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1875 (select marks 3) ⟨4323462078517298175902,4323464324125200686686,24290906636095,24290917595794,p1363,true⟩) 4325767884075358612036 4325770130970090029786 24291492883571 24291503847366 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1875 ⟨4323462078517298175902,4323464324125200686686,24290906636095,24290917595794,p1363,true⟩) 4325767884075358612036 4325770130970090029786 24291492883571 24291503847366 = true :=
  Parallel.done (i:=1875) mask leaf

end Psi094.Range32.Chunks.C1363
