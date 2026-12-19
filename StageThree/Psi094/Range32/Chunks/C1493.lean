import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1493
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4204789760
theorem step0 : Link 4204789760 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4204789760 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4204789760 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4204789760 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4204789760 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2005 (select marks 3) ⟨4623207168615044197341,4623209600476211591815,24364612525123,24364624017302,p1493,true⟩) 4625509357777225920104 4625511791280244206760 24365160770839 24365172267114 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2005 ⟨4623207168615044197341,4623209600476211591815,24364612525123,24364624017302,p1493,true⟩) 4625509357777225920104 4625511791280244206760 24365160770839 24365172267114 = true :=
  Parallel.done (i:=2005) mask leaf

end Psi094.Range32.Chunks.C1493
