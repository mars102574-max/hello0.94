import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1454
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4123000832
theorem step0 : Link 4123000832 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4123000832 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4123000832 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4123000832 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4123000832 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1966 (select marks 3) ⟨4533285326463047341702,4533287702224350971917,24343014869832,24343026202267,p1454,true⟩) 4535593533064056479112 4535595910418465051563 24343573988515 24343585325046 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1966 ⟨4533285326463047341702,4533287702224350971917,24343014869832,24343026202267,p1454,true⟩) 4535593533064056479112 4535595910418465051563 24343573988515 24343585325046 = true :=
  Parallel.done (i:=1966) mask leaf

end Psi094.Range32.Chunks.C1454
