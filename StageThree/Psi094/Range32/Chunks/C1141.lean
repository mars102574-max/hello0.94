import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1141
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3466592256
theorem step0 : Link 3466592256 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3466592256 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3466592256 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3466592256 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3466592256 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1653 (select marks 3) ⟨3811548184036226627754,3811550143743943034916,24152350184512,24152360234899,p1141,true⟩) 3813850792000143245344 3813852752839110399212 24153015142331 24153025196814 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1653 ⟨3811548184036226627754,3811550143743943034916,24152350184512,24152360234899,p1141,true⟩) 3813850792000143245344 3813852752839110399212 24153015142331 24153025196814 = true :=
  Parallel.done (i:=1653) mask leaf

end Psi094.Range32.Chunks.C1141
