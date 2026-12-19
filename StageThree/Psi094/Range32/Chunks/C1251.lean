import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1251
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3697278976
theorem step0 : Link 3697278976 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3697278976 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3697278976 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3697278976 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3697278976 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1763 (select marks 3) ⟨4065214080797442330822,4065216177899910145556,24223186052775,24223196553722,p1251,true⟩) 4067520617901655180508 4067522716357278395844 24223809533040 24223820038083 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1763 ⟨4065214080797442330822,4065216177899910145556,24223186052775,24223196553722,p1251,true⟩) 4067520617901655180508 4067522716357278395844 24223809533040 24223820038083 = true :=
  Parallel.done (i:=1763) mask leaf

end Psi094.Range32.Chunks.C1251
