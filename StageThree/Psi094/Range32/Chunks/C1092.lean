import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1092
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3363831808
theorem step0 : Link 3363831808 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3363831808 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3363831808 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3363831808 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3363831808 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1604 (select marks 3) ⟨3698548516933845958462,3698550418947503952623,24119264555457,24119274405140,p1092,true⟩) 3700848960569573113672 3700850863683512999815 24119949820584 24119959674363 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1604 ⟨3698548516933845958462,3698550418947503952623,24119264555457,24119274405140,p1092,true⟩) 3700848960569573113672 3700850863683512999815 24119949820584 24119959674363 = true :=
  Parallel.done (i:=1604) mask leaf

end Psi094.Range32.Chunks.C1092
