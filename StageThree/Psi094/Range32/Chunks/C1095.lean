import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1095
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3370123264
theorem step0 : Link 3370123264 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3370123264 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3370123264 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3370123264 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3370123264 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1607 (select marks 3) ⟨3705460206538672095729,3705462112066556433100,24121319070885,24121328932856,p1095,true⟩) 3707768637297896328309 3707770544126427582479 24122003057126 24122012923193 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1607 ⟨3705460206538672095729,3705462112066556433100,24121319070885,24121328932856,p1095,true⟩) 3707768637297896328309 3707770544126427582479 24122003057126 24122012923193 = true :=
  Parallel.done (i:=1607) mask leaf

end Psi094.Range32.Chunks.C1095
