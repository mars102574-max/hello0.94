import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1213
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3617587200
theorem step0 : Link 3617587200 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3617587200 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3617587200 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3617587200 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3617587200 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1725 (select marks 3) ⟨3977569210328083925306,3977571259418704652351,24199227946668,24199238291967,p1213,true⟩) 3979877290301462182929 3979879340706576780137 24199865157653 24199875507048 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1725 ⟨3977569210328083925306,3977571259418704652351,24199227946668,24199238291967,p1213,true⟩) 3979877290301462182929 3979879340706576780137 24199865157653 24199875507048 = true :=
  Parallel.done (i:=1725) mask leaf

end Psi094.Range32.Chunks.C1213
