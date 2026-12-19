import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1122
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3426746368
theorem step0 : Link 3426746368 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3426746368 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3426746368 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3426746368 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3426746368 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1634 (select marks 3) ⟨3767724490801895494017,3767726428453286225095,24139638970710,24139648943273,p1122,true⟩) 3770034976022903516419 3770036914902404808446 24140311658264 24140321634923 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1634 ⟨3767724490801895494017,3767726428453286225095,24139638970710,24139648943273,p1122,true⟩) 3770034976022903516419 3770036914902404808446 24140311658264 24140321634923 = true :=
  Parallel.done (i:=1634) mask leaf

end Psi094.Range32.Chunks.C1122
