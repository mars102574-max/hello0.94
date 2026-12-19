import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1380
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3967811584
theorem step0 : Link 3967811584 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3967811584 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3967811584 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3967811584 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3967811584 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1892 (select marks 3) ⟨4362676928145512167548,4362679197558136477772,24300830579529,24300841608860,p1380,true⟩) 4364979805554913976727 4364982076301061874335 24301411560817 24301422594244 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1892 ⟨4362676928145512167548,4362679197558136477772,24300830579529,24300841608860,p1380,true⟩) 4364979805554913976727 4364982076301061874335 24301411560817 24301422594244 = true :=
  Parallel.done (i:=1892) mask leaf

end Psi094.Range32.Chunks.C1380
