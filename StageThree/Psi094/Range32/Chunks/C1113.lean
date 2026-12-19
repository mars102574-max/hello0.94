import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1113
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3407872000
theorem step0 : Link 3407872000 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3407872000 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3407872000 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3407872000 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3407872000 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1625 (select marks 3) ⟨3746963692077489535564,3746965619046699806430,24133566190577,24133576126276,p1113,true⟩) 3749270253637161078723 3749272181927417969374 24134242602654 24134252542449 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1625 ⟨3746963692077489535564,3746965619046699806430,24133566190577,24133576126276,p1113,true⟩) 3749270253637161078723 3749272181927417969374 24134242602654 24134252542449 = true :=
  Parallel.done (i:=1625) mask leaf

end Psi094.Range32.Chunks.C1113
