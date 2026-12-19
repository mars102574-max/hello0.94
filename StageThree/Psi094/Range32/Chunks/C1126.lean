import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1126
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3435134976
theorem step0 : Link 3435134976 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3435134976 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3435134976 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3435134976 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3435134976 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1638 (select marks 3) ⟨3776944595550949694414,3776946538004999011186,24142327255107,24142337244054,p1126,true⟩) 3779247286397977983453 3779249229973827886223 24142998300453 24143008293496 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1638 ⟨3776944595550949694414,3776946538004999011186,24142327255107,24142337244054,p1126,true⟩) 3779247286397977983453 3779249229973827886223 24142998300453 24143008293496 = true :=
  Parallel.done (i:=1638) mask leaf

end Psi094.Range32.Chunks.C1126
