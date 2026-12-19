import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1284
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3766484992
theorem step0 : Link 3766484992 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3766484992 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3766484992 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3766484992 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3766484992 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1796 (select marks 3) ⟨4141322353945188893197,4141324493071877000746,24243576490042,24243587126157,p1284,true⟩) 4143635438396781493947 4143637578915027288277 24244188517514 24244199157725 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1796 ⟨4141322353945188893197,4141324493071877000746,24243576490042,24243587126157,p1284,true⟩) 4143635438396781493947 4143637578915027288277 24244188517514 24244199157725 = true :=
  Parallel.done (i:=1796) mask leaf

end Psi094.Range32.Chunks.C1284
