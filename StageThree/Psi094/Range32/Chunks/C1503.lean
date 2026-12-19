import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1503
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4225761280
theorem step0 : Link 4225761280 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4225761280 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4225761280 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4225761280 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4225761280 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2015 (select marks 3) ⟨4646262615019085919178,4646265062098502707716,24370082719240,24370094252379,p1503,true⟩) 4648563944109985259353 4648566392586669335470 24370628244791 24370639782026 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2015 ⟨4646262615019085919178,4646265062098502707716,24370082719240,24370094252379,p1503,true⟩) 4648563944109985259353 4648566392586669335470 24370628244791 24370639782026 = true :=
  Parallel.done (i:=2015) mask leaf

end Psi094.Range32.Chunks.C1503
