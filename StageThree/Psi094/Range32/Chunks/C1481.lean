import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1481
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4179623936
theorem step0 : Link 4179623936 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4179623936 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4179623936 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4179623936 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4179623936 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1993 (select marks 3) ⟨4595521134563514372575,4595523549266115395589,24358012164459,24358023607486,p1481,true⟩) 4597826548817907534081 4597828965148113118840 24358563710391 24358575157514 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1993 ⟨4595521134563514372575,4595523549266115395589,24358012164459,24358023607486,p1481,true⟩) 4597826548817907534081 4597828965148113118840 24358563710391 24358575157514 = true :=
  Parallel.done (i:=1993) mask leaf

end Psi094.Range32.Chunks.C1481
