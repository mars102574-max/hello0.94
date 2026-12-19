import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1224
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3640655872
theorem step0 : Link 3640655872 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3640655872 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3640655872 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3640655872 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3640655872 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1736 (select marks 3) ⟨4002953052198903128584,4002955114988039041790,24206217038454,24206227428809,p1224,true⟩) 4005262621615377250438 4005264685730944813452 24206850212951 24206860607402 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1736 ⟨4002953052198903128584,4002955114988039041790,24206217038454,24206227428809,p1224,true⟩) 4005262621615377250438 4005264685730944813452 24206850212951 24206860607402 = true :=
  Parallel.done (i:=1736) mask leaf

end Psi094.Range32.Chunks.C1224
