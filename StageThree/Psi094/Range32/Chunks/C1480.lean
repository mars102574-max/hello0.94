import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1480
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4177526784
theorem step0 : Link 4177526784 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4177526784 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4177526784 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4177526784 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4177526784 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1992 (select marks 3) ⟨4593217526045752688135,4593219939615369498809,24357460341714,24357471780645,p1480,true⟩) 4595521134563514372575 4595523549266115395589 24358012164459 24358023607486 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1992 ⟨4593217526045752688135,4593219939615369498809,24357460341714,24357471780645,p1480,true⟩) 4595521134563514372575 4595523549266115395589 24358012164459 24358023607486 = true :=
  Parallel.done (i:=1992) mask leaf

end Psi094.Range32.Chunks.C1480
