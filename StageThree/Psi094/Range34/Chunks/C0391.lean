import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0391
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5114953728
theorem step0 : Link 5114953728 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5114953728 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5114953728 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5114953728 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5114953728 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5114953728 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5114953728 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5114953728 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5114953728 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2439 (select marks 7) ⟨5623943430145546734464,5623946405128852548399,24580054232539,24580067502382,Data.p0391,true⟩) 5626242763618219709176 5626245739943892151456 24580504941955 24580518215894 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2439 ⟨5623943430145546734464,5623946405128852548399,24580054232539,24580067502382,Data.p0391,true⟩) 5626242763618219709176 5626245739943892151456 24580504941955 24580518215894 = true :=
  finish (i:=2439) mask leaf

end Psi094.Range34.Chunks.C0391
