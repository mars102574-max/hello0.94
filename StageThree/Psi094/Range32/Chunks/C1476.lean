import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1476
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4169138176
theorem step0 : Link 4169138176 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4169138176 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4169138176 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4169138176 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4169138176 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1988 (select marks 3) ⟨4584004041449583441578,4584006448286449676601,24355250277046,24355261699593,p1476,true⟩) 4586309827679705223274 4586312236137499903693 24355803209824 24355814636467 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1988 ⟨4584004041449583441578,4584006448286449676601,24355250277046,24355261699593,p1476,true⟩) 4586309827679705223274 4586312236137499903693 24355803209824 24355814636467 = true :=
  Parallel.done (i:=1988) mask leaf

end Psi094.Range32.Chunks.C1476
