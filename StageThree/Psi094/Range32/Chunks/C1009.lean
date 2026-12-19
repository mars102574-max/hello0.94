import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1009
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3189768192
theorem step0 : Link 3189768192 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3189768192 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3189768192 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3189768192 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3189768192 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1521 (select marks 3) ⟨3507179663981471625785,3507181470889023014079,24060844952333,24060854462048,p1009,true⟩) 3509488071978167742018 3509489880016810106356 24061567599802 24061577113613 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1521 ⟨3507179663981471625785,3507181470889023014079,24060844952333,24060854462048,p1009,true⟩) 3509488071978167742018 3509489880016810106356 24061567599802 24061577113613 = true :=
  Parallel.done (i:=1521) mask leaf

end Psi094.Range32.Chunks.C1009
