import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1325
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3852468224
theorem step0 : Link 3852468224 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3852468224 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3852468224 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3852468224 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3852468224 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1837 (select marks 3) ⟨4235853673785402344809,4235855867919944698370,24268394388296,24268405192347,p1325,true⟩) 4238157961820689653215 4238160157388547824777 24268992759584 24269003567731 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1837 ⟨4235853673785402344809,4235855867919944698370,24268394388296,24268405192347,p1325,true⟩) 4238157961820689653215 4238160157388547824777 24268992759584 24269003567731 = true :=
  Parallel.done (i:=1837) mask leaf

end Psi094.Range32.Chunks.C1325
