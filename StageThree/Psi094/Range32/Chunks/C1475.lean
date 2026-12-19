import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1475
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4167041024
theorem step0 : Link 4167041024 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4167041024 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4167041024 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4167041024 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4167041024 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1987 (select marks 3) ⟨4581696846310566901672,4581699251527253306036,24354697066060,24354708484511,p1475,true⟩) 4584004041449583441578 4584006448286449676601 24355250277046 24355261699593 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1987 ⟨4581696846310566901672,4581699251527253306036,24354697066060,24354708484511,p1475,true⟩) 4584004041449583441578 4584006448286449676601 24355250277046 24355261699593 = true :=
  Parallel.done (i:=1987) mask leaf

end Psi094.Range32.Chunks.C1475
