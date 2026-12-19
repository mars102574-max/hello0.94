import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1222
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3636461568
theorem step0 : Link 3636461568 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3636461568 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3636461568 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3636461568 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3636461568 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1734 (select marks 3) ⟨3998333477179897358601,3998335537456080559062,24204949594517,24204959976680,p1222,true⟩) 4000642865337526826284 4000644926800838864014 24205583499114 24205593885373 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1734 ⟨3998333477179897358601,3998335537456080559062,24204949594517,24204959976680,p1222,true⟩) 4000642865337526826284 4000644926800838864014 24205583499114 24205593885373 = true :=
  Parallel.done (i:=1734) mask leaf

end Psi094.Range32.Chunks.C1222
