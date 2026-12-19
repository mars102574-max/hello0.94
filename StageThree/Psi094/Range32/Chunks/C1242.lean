import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1242
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3678404608
theorem step0 : Link 3678404608 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3678404608 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3678404608 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3678404608 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3678404608 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1754 (select marks 3) ⟨4044473629785517529205,4044475715202834355358,24217558763325,24217569227408,p1242,true⟩) 4046777960177181233783 4046780046937165419661 24218185441852 24218195910031 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1754 ⟨4044473629785517529205,4044475715202834355358,24217558763325,24217569227408,p1242,true⟩) 4046777960177181233783 4046780046937165419661 24218185441852 24218195910031 = true :=
  Parallel.done (i:=1754) mask leaf

end Psi094.Range32.Chunks.C1242
