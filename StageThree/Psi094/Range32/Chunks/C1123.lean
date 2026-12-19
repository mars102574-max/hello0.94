import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1123
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3428843520
theorem step0 : Link 3428843520 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3428843520 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3428843520 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3428843520 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3428843520 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1635 (select marks 3) ⟨3770034976022903516419,3770036914902404808446,24140311658264,24140321634923,p1123,true⟩) 3772338645467500855139 3772340585573220174199 24140983934512 24140993915267 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1635 ⟨3770034976022903516419,3770036914902404808446,24140311658264,24140321634923,p1123,true⟩) 3772338645467500855139 3772340585573220174199 24140983934512 24140993915267 = true :=
  Parallel.done (i:=1635) mask leaf

end Psi094.Range32.Chunks.C1123
