import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1506
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4232052736
theorem step0 : Link 4232052736 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4232052736 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4232052736 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4232052736 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4232052736 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2018 (select marks 3) ⟨4653177577236113154833,4653180029032263593628,24371718484575,24371730030002,p1506,true⟩) 4655482350990336605725 4655484804188137091854 24372263199336 24372274748859 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2018 ⟨4653177577236113154833,4653180029032263593628,24371718484575,24371730030002,p1506,true⟩) 4655482350990336605725 4655484804188137091854 24372263199336 24372274748859 = true :=
  Parallel.done (i:=2018) mask leaf

end Psi094.Range32.Chunks.C1506
