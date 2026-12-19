import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0977
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3122659328
theorem step0 : Link 3122659328 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3122659328 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3122659328 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3122659328 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3122659328 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1489 (select marks 3) ⟨3433386785264495782807,3433388557054629576902,24037465825521,24037475204164,p0977,true⟩) 3435698672074916683668 3435700444972941957342 24038203998207 24038213380946 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1489 ⟨3433386785264495782807,3433388557054629576902,24037465825521,24037475204164,p0977,true⟩) 3435698672074916683668 3435700444972941957342 24038203998207 24038213380946 = true :=
  Parallel.done (i:=1489) mask leaf

end Psi094.Range32.Chunks.C0977
