import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1483
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4183818240
theorem step0 : Link 4183818240 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4183818240 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4183818240 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4183818240 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4183818240 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1995 (select marks 3) ⟨4600132258871964094814,4600134676830937529181,24359114979789,24359126431008,p1483,true⟩) 4602440006474541625819 4602442425817203741098 24359665972930 24359677428245 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1995 ⟨4600132258871964094814,4600134676830937529181,24359114979789,24359126431008,p1483,true⟩) 4602440006474541625819 4602442425817203741098 24359665972930 24359677428245 = true :=
  Parallel.done (i:=1995) mask leaf

end Psi094.Range32.Chunks.C1483
