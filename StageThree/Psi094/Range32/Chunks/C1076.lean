import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1076
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3330277376
theorem step0 : Link 3330277376 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3330277376 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3330277376 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3330277376 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3330277376 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1588 (select marks 3) ⟨3661664217006971620133,3661666100245887750241,24108241827762,24108251611909,p1076,true⟩) 3663974265622596335481 3663976150140939429366 24108933995175 24108943783418 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1588 ⟨3661664217006971620133,3661666100245887750241,24108241827762,24108251611909,p1076,true⟩) 3663974265622596335481 3663976150140939429366 24108933995175 24108943783418 = true :=
  Parallel.done (i:=1588) mask leaf

end Psi094.Range32.Chunks.C1076
