import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1278
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3753902080
theorem step0 : Link 3753902080 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3753902080 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3753902080 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3753902080 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3753902080 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1790 (select marks 3) ⟨4127490540288110242650,4127492671584125520540,24239897153629,24239907765168,p1278,true⟩) 4129792062756717957608 4129794195275016988847 24240511232028 24240521847663 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1790 ⟨4127490540288110242650,4127492671584125520540,24239897153629,24239907765168,p1278,true⟩) 4129792062756717957608 4129794195275016988847 24240511232028 24240521847663 = true :=
  Parallel.done (i:=1790) mask leaf

end Psi094.Range32.Chunks.C1278
