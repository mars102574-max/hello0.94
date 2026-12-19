import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1218
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3628072960
theorem step0 : Link 3628072960 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3628072960 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3628072960 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3628072960 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3628072960 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1730 (select marks 3) ⟨3989106841399113714913,3989108896665994802765,24202410315081,24202420680860,p1218,true⟩) 3991417572612478186047 3991419628928456856319 24203045684945 24203056054820 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1730 ⟨3989106841399113714913,3989108896665994802765,24202410315081,24202420680860,p1218,true⟩) 3991417572612478186047 3991419628928456856319 24203045684945 24203056054820 = true :=
  Parallel.done (i:=1730) mask leaf

end Psi094.Range32.Chunks.C1218
