import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1301
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3802136576
theorem step0 : Link 3802136576 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3802136576 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3802136576 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3802136576 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3802136576 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1813 (select marks 3) ⟨4180521066834023743382,4180523229086675747901,24253934906485,24253945612232,p1301,true⟩) 4182831355593156342262 4182833519254866300597 24254541196701 24254551906544 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1813 ⟨4180521066834023743382,4180523229086675747901,24253934906485,24253945612232,p1301,true⟩) 4182831355593156342262 4182833519254866300597 24254541196701 24254551906544 = true :=
  Parallel.done (i:=1813) mask leaf

end Psi094.Range32.Chunks.C1301
