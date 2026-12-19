import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1216
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3623878656
theorem step0 : Link 3623878656 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3623878656 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3623878656 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3623878656 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3623878656 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1728 (select marks 3) ⟨3984497359531491123903,3984499412300618360032,24201138472819,24201148830406,p1216,true⟩) 3986801713239670189212 3986803767189526022342 24201774577850 24201784939533 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1728 ⟨3984497359531491123903,3984499412300618360032,24201138472819,24201148830406,p1216,true⟩) 3986801713239670189212 3986803767189526022342 24201774577850 24201784939533 = true :=
  Parallel.done (i:=1728) mask leaf

end Psi094.Range32.Chunks.C1216
