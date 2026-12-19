import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1300
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3800039424
theorem step0 : Link 3800039424 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3800039424 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3800039424 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3800039424 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3800039424 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1812 (select marks 3) ⟨4178213624975446669025,4178215785821434761225,24253328281759,24253338983410,p1300,true⟩) 4180521066834023743382 4180523229086675747901 24253934906485 24253945612232 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1812 ⟨4178213624975446669025,4178215785821434761225,24253328281759,24253338983410,p1300,true⟩) 4180521066834023743382 4180523229086675747901 24253934906485 24253945612232 = true :=
  Parallel.done (i:=1812) mask leaf

end Psi094.Range32.Chunks.C1300
