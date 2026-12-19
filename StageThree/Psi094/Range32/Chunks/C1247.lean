import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1247
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3688890368
theorem step0 : Link 3688890368 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3688890368 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3688890368 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3688890368 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3688890368 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1759 (select marks 3) ⟨4055987812304614957309,4055989904152576436092,24220688590204,24220699074767,p1247,true⟩) 4058297054531133580171 4058299147582967405025 24221313487878 24221323976537 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1759 ⟨4055987812304614957309,4055989904152576436092,24220688590204,24220699074767,p1247,true⟩) 4058297054531133580171 4058299147582967405025 24221313487878 24221323976537 = true :=
  Parallel.done (i:=1759) mask leaf

end Psi094.Range32.Chunks.C1247
