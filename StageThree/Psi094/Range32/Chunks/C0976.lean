import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0976
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3120562176
theorem step0 : Link 3120562176 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3120562176 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3120562176 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3120562176 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3120562176 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1488 (select marks 3) ⟨3431078971664391023844,3431080742417097841786,24036727156915,24036736531462,p0976,true⟩) 3433386785264495782807 3433388557054629576902 24037465825521 24037475204164 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1488 ⟨3431078971664391023844,3431080742417097841786,24036727156915,24036736531462,p0976,true⟩) 3433386785264495782807 3433388557054629576902 24037465825521 24037475204164 = true :=
  Parallel.done (i:=1488) mask leaf

end Psi094.Range32.Chunks.C0976
