import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1010
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3191865344
theorem step0 : Link 3191865344 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3191865344 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3191865344 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3191865344 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3191865344 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1522 (select marks 3) ⟨3509488071978167742018,3509489880016810106356,24061567599802,24061577113613,p1010,true⟩) 3511787898977332569833 3511789708219935064607 24062289772626 24062299290533 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1522 ⟨3509488071978167742018,3509489880016810106356,24061567599802,24061577113613,p1010,true⟩) 3511787898977332569833 3511789708219935064607 24062289772626 24062299290533 = true :=
  Parallel.done (i:=1522) mask leaf

end Psi094.Range32.Chunks.C1010
