import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1442
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4097835008
theorem step0 : Link 4097835008 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4097835008 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4097835008 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4097835008 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4097835008 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1954 (select marks 3) ⟨4505605280245665028151,4505607639046115738443,24336283173980,24336294457263,p1442,true⟩) 4507906630833492364400 4507908990980470540314 24336845725489 24336857012868 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1954 ⟨4505605280245665028151,4505607639046115738443,24336283173980,24336294457263,p1442,true⟩) 4507906630833492364400 4507908990980470540314 24336845725489 24336857012868 = true :=
  Parallel.done (i:=1954) mask leaf

end Psi094.Range32.Chunks.C1442
