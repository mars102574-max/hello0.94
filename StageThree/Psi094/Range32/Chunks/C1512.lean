import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1512
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4244635648
theorem step0 : Link 4244635648 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4244635648 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4244635648 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4244635648 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4244635648 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2024 (select marks 3) ⟨4667010984146189406932,4667013445703796662231,24374982732550,24374994302553,p1512,true⟩) 4669318686998436380020 4669321149701828931646 24375525832935 24375537407034 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2024 ⟨4667010984146189406932,4667013445703796662231,24374982732550,24374994302553,p1512,true⟩) 4669318686998436380020 4669321149701828931646 24375525832935 24375537407034 = true :=
  Parallel.done (i:=2024) mask leaf

end Psi094.Range32.Chunks.C1512
