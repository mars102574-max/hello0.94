import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1349
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3902799872
theorem step0 : Link 3902799872 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3902799872 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3902799872 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3902799872 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3902799872 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1861 (select marks 3) ⟨4291193909968183986833,4291196135956295063315,24282666180043,24282677082398,p1349,true⟩) 4293503620063805117026 4293505847701205659770 24283256836598 24283267743049 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1861 ⟨4291193909968183986833,4291196135956295063315,24282666180043,24282677082398,p1349,true⟩) 4293503620063805117026 4293505847701205659770 24283256836598 24283267743049 = true :=
  Parallel.done (i:=1861) mask leaf

end Psi094.Range32.Chunks.C1349
