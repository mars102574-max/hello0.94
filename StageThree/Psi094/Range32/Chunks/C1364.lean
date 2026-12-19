import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1364
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3934257152
theorem step0 : Link 3934257152 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3934257152 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3934257152 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3934257152 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3934257152 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1876 (select marks 3) ⟨4325767884075358612036,4325770130970090029786,24291492883571,24291503847366,p1364,true⟩) 4328070393032291556081 4328072641212824829307 24292078818629 24292089786520 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1876 ⟨4325767884075358612036,4325770130970090029786,24291492883571,24291503847366,p1364,true⟩) 4328070393032291556081 4328072641212824829307 24292078818629 24292089786520 = true :=
  Parallel.done (i:=1876) mask leaf

end Psi094.Range32.Chunks.C1364
