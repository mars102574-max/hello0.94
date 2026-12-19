import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1472
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4160749568
theorem step0 : Link 4160749568 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4160749568 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4160749568 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4160749568 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4160749568 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1984 (select marks 3) ⟨4574792212757488600507,4574794614313922589530,24353035761062,24353047167225,p1472,true⟩) 4577096340410337349546 4577098743339441949442 24353589808349 24353601218608 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1984 ⟨4574792212757488600507,4574794614313922589530,24353035761062,24353047167225,p1472,true⟩) 4577096340410337349546 4577098743339441949442 24353589808349 24353601218608 = true :=
  Parallel.done (i:=1984) mask leaf

end Psi094.Range32.Chunks.C1472
