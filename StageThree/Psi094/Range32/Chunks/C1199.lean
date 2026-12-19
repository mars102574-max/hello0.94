import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1199
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3588227072
theorem step0 : Link 3588227072 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3588227072 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3588227072 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3588227072 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3588227072 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1711 (select marks 3) ⟨3945304337675102477892,3945306369256171520660,24190267998602,24190278286557,p1199,true⟩) 3947607676832547650945 3947609709469643595042 24190910421970 24190920714021 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1711 ⟨3945304337675102477892,3945306369256171520660,24190267998602,24190278286557,p1199,true⟩) 3947607676832547650945 3947609709469643595042 24190910421970 24190920714021 = true :=
  Parallel.done (i:=1711) mask leaf

end Psi094.Range32.Chunks.C1199
