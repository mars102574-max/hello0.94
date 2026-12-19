import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1282
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3762290688
theorem step0 : Link 3762290688 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3762290688 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3762290688 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3762290688 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3762290688 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1794 (select marks 3) ⟨4136714615287954184303,4136716751643691901958,24242351412107,24242362040030,p1282,true⟩) 4139019170705296237879 4139021308446238698550 24242964121697 24242974753716 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1794 ⟨4136714615287954184303,4136716751643691901958,24242351412107,24242362040030,p1282,true⟩) 4139019170705296237879 4139021308446238698550 24242964121697 24242974753716 = true :=
  Parallel.done (i:=1794) mask leaf

end Psi094.Range32.Chunks.C1282
