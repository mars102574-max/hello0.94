import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1016
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3204448256
theorem step0 : Link 3204448256 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3204448256 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3204448256 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3204448256 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3204448256 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1528 (select marks 3) ⟨3523325055122982181462,3523326869958280891579,24065893538790,24065903077177,p1016,true⟩) 3525630975168542845695 3525632791062318562191 24066612876771 24066622419254 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1528 ⟨3523325055122982181462,3523326869958280891579,24065893538790,24065903077177,p1016,true⟩) 3525630975168542845695 3525632791062318562191 24066612876771 24066622419254 = true :=
  Parallel.done (i:=1528) mask leaf

end Psi094.Range32.Chunks.C1016
