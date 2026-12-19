import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1143
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3470786560
theorem step0 : Link 3470786560 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3470786560 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3470786560 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3470786560 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3470786560 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1655 (select marks 3) ⟨3816160612575306606737,3816162574994396100128,24153679698241,24153689756820,p1143,true⟩) 3818456825744015014288 3818458789292715286908 24154343852724 24154353915399 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1655 ⟨3816160612575306606737,3816162574994396100128,24153679698241,24153689756820,p1143,true⟩) 3818456825744015014288 3818458789292715286908 24154343852724 24154353915399 = true :=
  Parallel.done (i:=1655) mask leaf

end Psi094.Range32.Chunks.C1143
