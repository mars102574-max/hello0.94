import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1455
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4125097984
theorem step0 : Link 4125097984 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4125097984 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4125097984 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4125097984 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4125097984 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1967 (select marks 3) ⟨4535593533064056479112,4535595910418465051563,24343573988515,24343585325046,p1455,true⟩) 4537901427533323802050 4537903806481852650418 24344132823021 24344144163648 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1967 ⟨4535593533064056479112,4535595910418465051563,24343573988515,24343585325046,p1455,true⟩) 4537901427533323802050 4537903806481852650418 24344132823021 24344144163648 = true :=
  Parallel.done (i:=1967) mask leaf

end Psi094.Range32.Chunks.C1455
