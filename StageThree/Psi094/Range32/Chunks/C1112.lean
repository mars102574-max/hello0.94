import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1112
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3405774848
theorem step0 : Link 3405774848 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3405774848 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3405774848 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3405774848 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3405774848 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1624 (select marks 3) ⟨3744660839246017828909,3744662764897158734479,24132889362117,24132899293720,p1112,true⟩) 3746963692077489535564 3746965619046699806430 24133566190577 24133576126276 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1624 ⟨3744660839246017828909,3744662764897158734479,24132889362117,24132899293720,p1112,true⟩) 3746963692077489535564 3746965619046699806430 24133566190577 24133576126276 = true :=
  Parallel.done (i:=1624) mask leaf

end Psi094.Range32.Chunks.C1112
