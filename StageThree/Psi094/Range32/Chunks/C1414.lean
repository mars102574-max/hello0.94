import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1414
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4039114752
theorem step0 : Link 4039114752 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4039114752 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4039114752 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4039114752 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4039114752 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1926 (select marks 3) ⟨4441049202486952921380,4441051519887101702215,24320413726202,24320424894797,p1414,true⟩) 4443351873989381601315 4443354192714231728150 24320984453944 24320995626635 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1926 ⟨4441049202486952921380,4441051519887101702215,24320413726202,24320424894797,p1414,true⟩) 4443351873989381601315 4443354192714231728150 24320984453944 24320995626635 = true :=
  Parallel.done (i:=1926) mask leaf

end Psi094.Range32.Chunks.C1414
