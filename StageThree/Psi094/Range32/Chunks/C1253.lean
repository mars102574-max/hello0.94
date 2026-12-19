import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1253
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3701473280
theorem step0 : Link 3701473280 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3701473280 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3701473280 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3701473280 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3701473280 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1765 (select marks 3) ⟨4069828643716561530172,4069830743231258536044,24224432659959,24224443169098,p1253,true⟩) 4072131956621962555996 4072134057193900324859 24225055433924 24225065947159 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1765 ⟨4069828643716561530172,4069830743231258536044,24224432659959,24224443169098,p1253,true⟩) 4072131956621962555996 4072134057193900324859 24225055433924 24225065947159 = true :=
  Parallel.done (i:=1765) mask leaf

end Psi094.Range32.Chunks.C1253
