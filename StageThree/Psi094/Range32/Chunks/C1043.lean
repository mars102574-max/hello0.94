import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1043
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3261071360
theorem step0 : Link 3261071360 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3261071360 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3261071360 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3261071360 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3261071360 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1555 (select marks 3) ⟨3585581427214279679816,3585583272685031470673,24085152361915,24085162010894,p1043,true⟩) 3587880161766506850676 3587882008558268170766 24085859213747 24085868866822 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1555 ⟨3585581427214279679816,3585583272685031470673,24085152361915,24085162010894,p1043,true⟩) 3587880161766506850676 3587882008558268170766 24085859213747 24085868866822 = true :=
  Parallel.done (i:=1555) mask leaf

end Psi094.Range32.Chunks.C1043
