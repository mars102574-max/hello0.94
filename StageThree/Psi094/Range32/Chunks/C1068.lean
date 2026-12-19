import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1068
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3313500160
theorem step0 : Link 3313500160 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3313500160 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3313500160 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3313500160 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3313500160 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1580 (select marks 3) ⟨3643205424286716976163,3643207298420193889011,24102688745708,24102698497087,p1068,true⟩) 3645508119868824572135 3645509995089229782093 24103384416671 24103394172146 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1580 ⟨3643205424286716976163,3643207298420193889011,24102688745708,24102698497087,p1068,true⟩) 3645508119868824572135 3645509995089229782093 24103384416671 24103394172146 = true :=
  Parallel.done (i:=1580) mask leaf

end Psi094.Range32.Chunks.C1068
