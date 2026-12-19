import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1051
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3277848576
theorem step0 : Link 3277848576 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3277848576 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3277848576 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3277848576 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3277848576 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1563 (select marks 3) ⟨3604010814454502086528,3604012669367571476160,24090794493506,24090804175253,p1051,true⟩) 3606317324773637811916 3606319180851275945075 24091497728560 24091507414403 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1563 ⟨3604010814454502086528,3604012669367571476160,24090794493506,24090804175253,p1051,true⟩) 3606317324773637811916 3606319180851275945075 24091497728560 24091507414403 = true :=
  Parallel.done (i:=1563) mask leaf

end Psi094.Range32.Chunks.C1051
