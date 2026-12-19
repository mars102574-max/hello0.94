import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1443
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4099932160
theorem step0 : Link 4099932160 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4099932160 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4099932160 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4099932160 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4099932160 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1955 (select marks 3) ⟨4507906630833492364400,4507908990980470540314,24336845725489,24336857012868,p1443,true⟩) 4510209969278332631088 4510212331001468994938 24337407989317 24337419280792 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1955 ⟨4507906630833492364400,4507908990980470540314,24336845725489,24336857012868,p1443,true⟩) 4510209969278332631088 4510212331001468994938 24337407989317 24337419280792 = true :=
  Parallel.done (i:=1955) mask leaf

end Psi094.Range32.Chunks.C1443
