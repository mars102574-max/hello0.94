import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1202
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3594518528
theorem step0 : Link 3594518528 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3594518528 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3594518528 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3594518528 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3594518528 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1714 (select marks 3) ⟨3952210034886048399188,3952212069990716814400,24192194143718,24192204443961,p1202,true⟩) 3954517710389087780745 3954519746797048837037 24192835442979 24192845747318 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1714 ⟨3952210034886048399188,3952212069990716814400,24192194143718,24192204443961,p1202,true⟩) 3954517710389087780745 3954519746797048837037 24192835442979 24192845747318 = true :=
  Parallel.done (i:=1714) mask leaf

end Psi094.Range32.Chunks.C1202
