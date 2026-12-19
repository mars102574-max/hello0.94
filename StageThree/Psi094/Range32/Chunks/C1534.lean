import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1534
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4290772992
theorem step0 : Link 4290772992 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4290772992 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4290772992 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4290772992 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4290772992 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2046 (select marks 3) ⟨4717744060202596136277,4717746555093248333265,24386869407055,24386881067170,p1534,true⟩) 4720049998055676204085 4720052494372962252828 24387406669029 24387418333240 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2046 ⟨4717744060202596136277,4717746555093248333265,24386869407055,24386881067170,p1534,true⟩) 4720049998055676204085 4720052494372962252828 24387406669029 24387418333240 = true :=
  Parallel.done (i:=2046) mask leaf

end Psi094.Range32.Chunks.C1534
