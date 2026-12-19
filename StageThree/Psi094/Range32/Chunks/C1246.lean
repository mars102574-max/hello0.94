import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1246
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3686793216
theorem step0 : Link 3686793216 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3686793216 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3686793216 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3686793216 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3686793216 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1758 (select marks 3) ⟨4053684588024906756557,4053686678380965657850,24220063337171,24220073817638,p1246,true⟩) 4055987812304614957309 4055989904152576436092 24220688590204 24220699074767 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1758 ⟨4053684588024906756557,4053686678380965657850,24220063337171,24220073817638,p1246,true⟩) 4055987812304614957309 4055989904152576436092 24220688590204 24220699074767 = true :=
  Parallel.done (i:=1758) mask leaf

end Psi094.Range32.Chunks.C1246
