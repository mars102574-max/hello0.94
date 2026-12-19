import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1366
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3938451456
theorem step0 : Link 3938451456 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3938451456 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3938451456 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3938451456 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3938451456 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1878 (select marks 3) ⟨4330381309947331487191,4330383559634745773680,24292664441603,24292675413590,p1366,true⟩) 4332689704236436255735 4332691955409260976046 24293249752823 24293260728906 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1878 ⟨4330381309947331487191,4330383559634745773680,24292664441603,24292675413590,p1366,true⟩) 4332689704236436255735 4332691955409260976046 24293249752823 24293260728906 = true :=
  Parallel.done (i:=1878) mask leaf

end Psi094.Range32.Chunks.C1366
