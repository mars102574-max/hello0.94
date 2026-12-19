import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1029
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3231711232
theorem step0 : Link 3231711232 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3231711232 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3231711232 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3231711232 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3231711232 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1541 (select marks 3) ⟨3553293017578947860825,3553294847081313191174,24075208423232,24075218014867,p1029,true⟩) 3555594677686491009489 3555596508252895117543 24075921694767 24075931290498 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1541 ⟨3553293017578947860825,3553294847081313191174,24075208423232,24075218014867,p1029,true⟩) 3555594677686491009489 3555596508252895117543 24075921694767 24075931290498 = true :=
  Parallel.done (i:=1541) mask leaf

end Psi094.Range32.Chunks.C1029
