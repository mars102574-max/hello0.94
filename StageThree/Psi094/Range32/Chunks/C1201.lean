import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1201
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3592421376
theorem step0 : Link 3592421376 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3592421376 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3592421376 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3592421376 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3592421376 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1713 (select marks 3) ⟨3949905311488133791188,3949907345421839799449,24191552470197,24191562766344,p1201,true⟩) 3952210034886048399188 3952212069990716814400 24192194143718 24192204443961 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1713 ⟨3949905311488133791188,3949907345421839799449,24191552470197,24191562766344,p1201,true⟩) 3952210034886048399188 3952212069990716814400 24192194143718 24192204443961 = true :=
  Parallel.done (i:=1713) mask leaf

end Psi094.Range32.Chunks.C1201
