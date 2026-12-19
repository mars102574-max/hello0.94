import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1058
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3292528640
theorem step0 : Link 3292528640 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3292528640 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3292528640 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3292528640 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3292528640 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1570 (select marks 3) ⟨3620150940016879560103,3620152802934555359107,24095707719488,24095717429907,p1058,true⟩) 3622457667500610419653 3622459531676364166294 24096407820085 24096417534600 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1570 ⟨3620150940016879560103,3620152802934555359107,24095707719488,24095717429907,p1058,true⟩) 3622457667500610419653 3622459531676364166294 24096407820085 24096417534600 = true :=
  Parallel.done (i:=1570) mask leaf

end Psi094.Range32.Chunks.C1058
