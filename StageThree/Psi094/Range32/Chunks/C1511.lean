import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1511
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4242538496
theorem step0 : Link 4242538496 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4242538496 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4242538496 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4242538496 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4242538496 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2023 (select marks 3) ⟨4664705859834626701755,4664708319692831280008,24374439363764,24374450929671,p1511,true⟩) 4667010984146189406932 4667013445703796662231 24374982732550 24374994302553 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2023 ⟨4664705859834626701755,4664708319692831280008,24374439363764,24374450929671,p1511,true⟩) 4667010984146189406932 4667013445703796662231 24374982732550 24374994302553 = true :=
  Parallel.done (i:=2023) mask leaf

end Psi094.Range32.Chunks.C1511
