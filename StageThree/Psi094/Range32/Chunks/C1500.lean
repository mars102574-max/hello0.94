import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1500
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4219469824
theorem step0 : Link 4219469824 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4219469824 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4219469824 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4219469824 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4219469824 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2012 (select marks 3) ⟨4639345729017849326943,4639348171903142314188,24368444516690,24368456037541,p1500,true⟩) 4641648584842020820456 4641651029122987260374 24368990855455 24369002380402 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2012 ⟨4639345729017849326943,4639348171903142314188,24368444516690,24368456037541,p1500,true⟩) 4641648584842020820456 4641651029122987260374 24368990855455 24369002380402 = true :=
  Parallel.done (i:=2012) mask leaf

end Psi094.Range32.Chunks.C1500
