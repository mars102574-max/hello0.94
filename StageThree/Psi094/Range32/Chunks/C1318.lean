import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1318
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3837788160
theorem step0 : Link 3837788160 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3837788160 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3837788160 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3837788160 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3837788160 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1830 (select marks 3) ⟨4219724478334359998145,4219726662620941245728,24264196646313,24264207421692,p1318,true⟩) 4222033960932690440280 4222036146474049841960 24264797305838 24264808085313 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1830 ⟨4219724478334359998145,4219726662620941245728,24264196646313,24264207421692,p1318,true⟩) 4222033960932690440280 4222036146474049841960 24264797305838 24264808085313 = true :=
  Parallel.done (i:=1830) mask leaf

end Psi094.Range32.Chunks.C1318
