import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0967
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3101687808
theorem step0 : Link 3101687808 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3101687808 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3101687808 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3101687808 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3101687808 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1479 (select marks 3) ⟨3410326944236943736151,3410328705072271450691,24030056712651,24030066050334,p0967,true⟩) 3412630549075056952860 3412632311007230988107 24030799874696 24030809216475 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1479 ⟨3410326944236943736151,3410328705072271450691,24030056712651,24030066050334,p0967,true⟩) 3412630549075056952860 3412632311007230988107 24030799874696 24030809216475 = true :=
  Parallel.done (i:=1479) mask leaf

end Psi094.Range32.Chunks.C0967
