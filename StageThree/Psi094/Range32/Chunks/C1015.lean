import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1015
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3202351104
theorem step0 : Link 3202351104 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3202351104 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3202351104 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3202351104 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3202351104 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1527 (select marks 3) ⟨3521014126221618872278,3521015939843128667375,24065173729881,24065183264172,p1015,true⟩) 3523325055122982181462 3523326869958280891579 24065893538790 24065903077177 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1527 ⟨3521014126221618872278,3521015939843128667375,24065173729881,24065183264172,p1015,true⟩) 3523325055122982181462 3523326869958280891579 24065893538790 24065903077177 = true :=
  Parallel.done (i:=1527) mask leaf

end Psi094.Range32.Chunks.C1015
