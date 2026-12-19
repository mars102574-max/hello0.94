import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1293
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3785359360
theorem step0 : Link 3785359360 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3785359360 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3785359360 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3785359360 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3785359360 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1805 (select marks 3) ⟨4162077559343682411046,4162079710523424799691,24249072511404,24249083184383,p1293,true⟩) 4164378655435991836515 4164380807685152890253 24249681488050 24249692165125 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1805 ⟨4162077559343682411046,4162079710523424799691,24249072511404,24249083184383,p1293,true⟩) 4164378655435991836515 4164380807685152890253 24249681488050 24249692165125 = true :=
  Parallel.done (i:=1805) mask leaf

end Psi094.Range32.Chunks.C1293
