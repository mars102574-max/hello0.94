import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1099
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3378511872
theorem step0 : Link 3378511872 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3378511872 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3378511872 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3378511872 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3378511872 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1611 (select marks 3) ⟨3714684425510282857506,3714686335919846724359,24124052466556,24124062344911,p1099,true⟩) 3716987882805151173641 3716989794320364209360 24124734755026 24124744637477 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1611 ⟨3714684425510282857506,3714686335919846724359,24124052466556,24124062344911,p1099,true⟩) 3716987882805151173641 3716989794320364209360 24124734755026 24124744637477 = true :=
  Parallel.done (i:=1611) mask leaf

end Psi094.Range32.Chunks.C1099
