import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1306
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3812622336
theorem step0 : Link 3812622336 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3812622336 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3812622336 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3812622336 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3812622336 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1818 (select marks 3) ⟨4192050529932058124262,4192052698895439587255,24256963019868,24256973746095,p1306,true⟩) 4194355867497593328360 4194358037873268674521 24257567643070 24257578373393 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1818 ⟨4192050529932058124262,4192052698895439587255,24256963019868,24256973746095,p1306,true⟩) 4194355867497593328360 4194358037873268674521 24257567643070 24257578373393 = true :=
  Parallel.done (i:=1818) mask leaf

end Psi094.Range32.Chunks.C1306
