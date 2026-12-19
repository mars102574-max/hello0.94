import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1497
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4213178368
theorem step0 : Link 4213178368 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4213178368 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4213178368 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4213178368 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4213178368 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2009 (select marks 3) ⟨4632425555947529226106,4632427994135450952199,24366803869660,24366815378223,p1497,true⟩) 4634737114137468312721 4634739553977577413736 24367351024062 24367362536721 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2009 ⟨4632425555947529226106,4632427994135450952199,24366803869660,24366815378223,p1497,true⟩) 4634737114137468312721 4634739553977577413736 24367351024062 24367362536721 = true :=
  Parallel.done (i:=2009) mask leaf

end Psi094.Range32.Chunks.C1497
