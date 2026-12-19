import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1174
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3535798272
theorem step0 : Link 3535798272 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3535798272 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3535798272 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3535798272 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3535798272 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1686 (select marks 3) ⟨3887653940445181666918,3887655941371015335381,24174084197513,24174094383068,p1174,true⟩) 3889966984088703135855 3889968986413831776252 24174736143945 24174746333596 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1686 ⟨3887653940445181666918,3887655941371015335381,24174084197513,24174094383068,p1174,true⟩) 3889966984088703135855 3889968986413831776252 24174736143945 24174746333596 = true :=
  Parallel.done (i:=1686) mask leaf

end Psi094.Range32.Chunks.C1174
