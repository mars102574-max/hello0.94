import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1235
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3663724544
theorem step0 : Link 3663724544 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3663724544 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3663724544 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3663724544 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3663724544 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1747 (select marks 3) ⟨4028316709378306886094,4028318785819249878339,24213161983879,24213172419290,p1235,true⟩) 4030620318949163507776 4030622396583361346528 24213791172715 24213801612222 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1747 ⟨4028316709378306886094,4028318785819249878339,24213161983879,24213172419290,p1235,true⟩) 4030620318949163507776 4030622396583361346528 24213791172715 24213801612222 = true :=
  Parallel.done (i:=1747) mask leaf

end Psi094.Range32.Chunks.C1235
