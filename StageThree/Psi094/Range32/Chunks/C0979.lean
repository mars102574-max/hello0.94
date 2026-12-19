import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0979
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3126853632
theorem step0 : Link 3126853632 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3126853632 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3126853632 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3126853632 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3126853632 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1491 (select marks 3) ⟨3438002360517513212676,3438004134520513250450,24038941675643,24038951062478,p0979,true⟩) 3440307297513639106500 3440309072760251068135 24039678858485 24039688249416 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1491 ⟨3438002360517513212676,3438004134520513250450,24038941675643,24038951062478,p0979,true⟩) 3440307297513639106500 3440309072760251068135 24039678858485 24039688249416 = true :=
  Parallel.done (i:=1491) mask leaf

end Psi094.Range32.Chunks.C0979
