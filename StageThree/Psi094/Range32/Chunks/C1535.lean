import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1535
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4292870144
theorem step0 : Link 4292870144 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4292870144 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4292870144 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4292870144 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4292870144 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2047 (select marks 3) ⟨4720049998055676204085,4720052494372962252828,24387406669029,24387418333240,p1535,true⟩) 4722353865701271474152 4722356363444560657007 24387943668709 24387955337016 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2047 ⟨4720049998055676204085,4720052494372962252828,24387406669029,24387418333240,p1535,true⟩) 4722353865701271474152 4722356363444560657007 24387943668709 24387955337016 = true :=
  Parallel.done (i:=2047) mask leaf

end Psi094.Range32.Chunks.C1535
