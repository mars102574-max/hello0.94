import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1277
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3751804928
theorem step0 : Link 3751804928 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3751804928 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3751804928 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3751804928 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3751804928 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1789 (select marks 3) ⟨4125184070771826541156,4125186200687126359848,24239282732071,24239293339514,p1277,true⟩) 4127490540288110242650 4127492671584125520540 24239897153629 24239907765168 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1789 ⟨4125184070771826541156,4125186200687126359848,24239282732071,24239293339514,p1277,true⟩) 4127490540288110242650 4127492671584125520540 24239897153629 24239907765168 = true :=
  Parallel.done (i:=1789) mask leaf

end Psi094.Range32.Chunks.C1277
