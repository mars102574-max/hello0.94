import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1507
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4234149888
theorem step0 : Link 4234149888 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4234149888 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4234149888 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4234149888 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4234149888 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2019 (select marks 3) ⟨4655482350990336605725,4655484804188137091854,24372263199336,24372274748859,p1507,true⟩) 4657790247109027476475 4657792701710619487721 24372807644367 24372819197986 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2019 ⟨4655482350990336605725,4655484804188137091854,24372263199336,24372274748859,p1507,true⟩) 4657790247109027476475 4657792701710619487721 24372807644367 24372819197986 = true :=
  Parallel.done (i:=2019) mask leaf

end Psi094.Range32.Chunks.C1507
