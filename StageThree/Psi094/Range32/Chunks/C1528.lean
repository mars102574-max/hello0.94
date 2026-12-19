import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1528
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4278190080
theorem step0 : Link 4278190080 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4278190080 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4278190080 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4278190080 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4278190080 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2040 (select marks 3) ⟨4703913183662715310262,4703915669474047268823,24383640310276,24383651945815,p1528,true⟩) 4706218791685178376115 4706221279459487069460 24384179152071 24384190791706 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2040 ⟨4703913183662715310262,4703915669474047268823,24383640310276,24383651945815,p1528,true⟩) 4706218791685178376115 4706221279459487069460 24384179152071 24384190791706 = true :=
  Parallel.done (i:=2040) mask leaf

end Psi094.Range32.Chunks.C1528
