import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1002
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3175088128
theorem step0 : Link 3175088128 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3175088128 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3175088128 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3175088128 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3175088128 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1514 (select marks 3) ⟨3491039777409727387497,3491041576417971690140,24055773077329,24055782558372,p1002,true⟩) 3493343212563668077898 3493345012621668965746 24056499064880 24056508550019 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1514 ⟨3491039777409727387497,3491041576417971690140,24055773077329,24055782558372,p1002,true⟩) 3493343212563668077898 3493345012621668965746 24056499064880 24056508550019 = true :=
  Parallel.done (i:=1514) mask leaf

end Psi094.Range32.Chunks.C1002
