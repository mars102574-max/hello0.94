import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1217
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3625975808
theorem step0 : Link 3625975808 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3625975808 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3625975808 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3625975808 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3625975808 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1729 (select marks 3) ⟨3986801713239670189212,3986803767189526022342,24201774577850,24201784939533,p1217,true⟩) 3989106841399113714913 3989108896665994802765 24202410315081 24202420680860 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1729 ⟨3986801713239670189212,3986803767189526022342,24201774577850,24201784939533,p1217,true⟩) 3989106841399113714913 3989108896665994802765 24202410315081 24202420680860 = true :=
  Parallel.done (i:=1729) mask leaf

end Psi094.Range32.Chunks.C1217
