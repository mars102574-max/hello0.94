import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1427
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4066377728
theorem step0 : Link 4066377728 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4066377728 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4066377728 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4066377728 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4066377728 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1939 (select marks 3) ⟨4471033331986231457481,4471035669298274996138,24327810178653,24327821400496,p1427,true⟩) 4473339464729543876893 4473341803598881629737 24328377080929 24328388306868 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1939 ⟨4471033331986231457481,4471035669298274996138,24327810178653,24327821400496,p1427,true⟩) 4473339464729543876893 4473341803598881629737 24328377080929 24328388306868 = true :=
  Parallel.done (i:=1939) mask leaf

end Psi094.Range32.Chunks.C1427
