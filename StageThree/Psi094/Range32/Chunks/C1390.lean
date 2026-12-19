import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1390
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3988783104
theorem step0 : Link 3988783104 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3988783104 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3988783104 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3988783104 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3988783104 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1902 (select marks 3) ⟨4385719543088666369058,4385721826166659894775,24306626623808,24306637694099,p1390,true⟩) 4388025297025092452527 4388027581206945211879 24307204551307 24307215625694 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1902 ⟨4385719543088666369058,4385721826166659894775,24306626623808,24306637694099,p1390,true⟩) 4388025297025092452527 4388027581206945211879 24307204551307 24307215625694 = true :=
  Parallel.done (i:=1902) mask leaf

end Psi094.Range32.Chunks.C1390
