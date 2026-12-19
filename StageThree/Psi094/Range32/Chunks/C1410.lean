import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1410
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4030726144
theorem step0 : Link 4030726144 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4030726144 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4030726144 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4030726144 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4030726144 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1922 (select marks 3) ⟨4431828186748995496966,4431830498426769549214,24318127848083,24318139000294,p1410,true⟩) 4434131067363218961680 4434133380575261421043 24318699763301 24318710919608 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1922 ⟨4431828186748995496966,4431830498426769549214,24318127848083,24318139000294,p1410,true⟩) 4434131067363218961680 4434133380575261421043 24318699763301 24318710919608 = true :=
  Parallel.done (i:=1922) mask leaf

end Psi094.Range32.Chunks.C1410
