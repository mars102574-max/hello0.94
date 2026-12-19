import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0970
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3107979264
theorem step0 : Link 3107979264 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3107979264 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3107979264 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3107979264 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3107979264 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1482 (select marks 3) ⟨3417242077850814446851,3417243841923092183388,24032284693555,24032294043526,p0970,true⟩) 3419545667872835815147 3419547432977607844213 24033026351724 24033035705791 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1482 ⟨3417242077850814446851,3417243841923092183388,24032284693555,24032294043526,p0970,true⟩) 3419545667872835815147 3419547432977607844213 24033026351724 24033035705791 = true :=
  Parallel.done (i:=1482) mask leaf

end Psi094.Range32.Chunks.C0970
