import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1196
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3581935616
theorem step0 : Link 3581935616 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3581935616 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3581935616 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3581935616 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3581935616 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1708 (select marks 3) ⟨3938389450581373975101,3938391478657437520085,24188338473280,24188348748947,p1196,true⟩) 3940694811197236627480 3940696840441233815638 24188982024700 24188992304463 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1708 ⟨3938389450581373975101,3938391478657437520085,24188338473280,24188348748947,p1196,true⟩) 3940694811197236627480 3940696840441233815638 24188982024700 24188992304463 = true :=
  Parallel.done (i:=1708) mask leaf

end Psi094.Range32.Chunks.C1196
