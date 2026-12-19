import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1479
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4175429632
theorem step0 : Link 4175429632 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4175429632 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4175429632 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4175429632 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4175429632 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1991 (select marks 3) ⟨4590914323224882334537,4590916734925199853305,24356908241880,24356919676715,p1479,true⟩) 4593217526045752688135 4593219939615369498809 24357460341714 24357471780645 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1991 ⟨4590914323224882334537,4590916734925199853305,24356908241880,24356919676715,p1479,true⟩) 4593217526045752688135 4593219939615369498809 24357460341714 24357471780645 = true :=
  Parallel.done (i:=1991) mask leaf

end Psi094.Range32.Chunks.C1479
