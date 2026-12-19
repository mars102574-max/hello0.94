import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1314
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3829399552
theorem step0 : Link 3829399552 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3829399552 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3829399552 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3829399552 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3829399552 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1826 (select marks 3) ⟨4210502211775123208481,4210504391056231642585,24261790721413,24261801480408,p1314,true⟩) 4212808080924019671229 4212810261283728486626 24262392696375 24262403459466 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1826 ⟨4210502211775123208481,4210504391056231642585,24261790721413,24261801480408,p1314,true⟩) 4212808080924019671229 4212810261283728486626 24262392696375 24262403459466 = true :=
  Parallel.done (i:=1826) mask leaf

end Psi094.Range32.Chunks.C1314
