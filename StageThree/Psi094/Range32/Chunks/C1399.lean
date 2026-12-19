import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1399
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4007657472
theorem step0 : Link 4007657472 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4007657472 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4007657472 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4007657472 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4007657472 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1911 (select marks 3) ⟨4406474404588227801612,4406476699463710160072,24311817067890,24311828175045,p1399,true⟩) 4408781246147645672874 4408783542753173222987 24312392274294 24312403385545 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1911 ⟨4406474404588227801612,4406476699463710160072,24311817067890,24311828175045,p1399,true⟩) 4408781246147645672874 4408783542753173222987 24312392274294 24312403385545 = true :=
  Parallel.done (i:=1911) mask leaf

end Psi094.Range32.Chunks.C1399
