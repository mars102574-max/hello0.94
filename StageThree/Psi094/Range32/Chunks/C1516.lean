import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1516
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4253024256
theorem step0 : Link 4253024256 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4253024256 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4253024256 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4253024256 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4253024256 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2028 (select marks 3) ⟨4676235679735564599395,4676238147718081597485,24377153526356,24377165112743,p1516,true⟩) 4678538956284000838457 4678541425411452456749 24377695555796 24377707146279 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2028 ⟨4676235679735564599395,4676238147718081597485,24377153526356,24377165112743,p1516,true⟩) 4678538956284000838457 4678541425411452456749 24377695555796 24377707146279 = true :=
  Parallel.done (i:=2028) mask leaf

end Psi094.Range32.Chunks.C1516
