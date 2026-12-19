import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1317
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3835691008
theorem step0 : Link 3835691008 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3835691008 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3835691008 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3835691008 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3835691008 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1829 (select marks 3) ⟨4217424042728906274077,4217426225593068089071,24263595658467,24263606429750,p1317,true⟩) 4219724478334359998145 4219726662620941245728 24264196646313 24264207421692 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1829 ⟨4217424042728906274077,4217426225593068089071,24263595658467,24263606429750,p1317,true⟩) 4219724478334359998145 4219726662620941245728 24264196646313 24264207421692 = true :=
  Parallel.done (i:=1829) mask leaf

end Psi094.Range32.Chunks.C1317
