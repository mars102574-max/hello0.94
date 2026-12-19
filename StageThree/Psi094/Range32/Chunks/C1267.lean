import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1267
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3730833408
theorem step0 : Link 3730833408 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3730833408 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3730833408 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3730833408 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3730833408 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1779 (select marks 3) ⟨4102123667886301551321,4102125785432757381856,24233119558085,24233130124568,p1267,true⟩) 4104431065814241892389 4104433184577858023149 24233737432432 24233748003011 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1779 ⟨4102123667886301551321,4102125785432757381856,24233119558085,24233130124568,p1267,true⟩) 4104431065814241892389 4104433184577858023149 24233737432432 24233748003011 = true :=
  Parallel.done (i:=1779) mask leaf

end Psi094.Range32.Chunks.C1267
