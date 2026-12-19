import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1477
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4171235328
theorem step0 : Link 4171235328 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4171235328 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4171235328 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4171235328 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4171235328 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1989 (select marks 3) ⟨4586309827679705223274,4586312236137499903693,24355803209824,24355814636467,p1477,true⟩) 4588610746281755244240 4588613156359528686310 24356355864675 24356367295414 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1989 ⟨4586309827679705223274,4586312236137499903693,24355803209824,24355814636467,p1477,true⟩) 4588610746281755244240 4588613156359528686310 24356355864675 24356367295414 = true :=
  Parallel.done (i:=1989) mask leaf

end Psi094.Range32.Chunks.C1477
