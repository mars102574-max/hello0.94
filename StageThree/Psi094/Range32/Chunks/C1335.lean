import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1335
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3873439744
theorem step0 : Link 3873439744 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3873439744 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3873439744 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3873439744 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3873439744 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1847 (select marks 3) ⟨4258914701278691316161,4258916909275554220480,24274363497449,24274374342460,p1335,true⟩) 4261220138687991479544 4261222347770229412521 24274958629907 24274969479014 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1847 ⟨4258914701278691316161,4258916909275554220480,24274363497449,24274374342460,p1335,true⟩) 4261220138687991479544 4261222347770229412521 24274958629907 24274969479014 = true :=
  Parallel.done (i:=1847) mask leaf

end Psi094.Range32.Chunks.C1335
