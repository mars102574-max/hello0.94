import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0974
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3116367872
theorem step0 : Link 3116367872 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3116367872 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3116367872 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3116367872 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3116367872 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1486 (select marks 3) ⟨3426466561854955217681,3426468330400753177570,24035248329282,24035257695637,p0974,true⟩) 3428772166467346540031 3428773936183625310097 24035987991725 24035997362176 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1486 ⟨3426466561854955217681,3426468330400753177570,24035248329282,24035257695637,p0974,true⟩) 3428772166467346540031 3428773936183625310097 24035987991725 24035997362176 = true :=
  Parallel.done (i:=1486) mask leaf

end Psi094.Range32.Chunks.C0974
