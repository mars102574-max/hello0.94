import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0837
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6050283520
theorem step0 : Link 6050283520 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6050283520 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6050283520 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6050283520 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6050283520 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6050283520 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6050283520 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6050283520 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6050283520 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2885 (select marks 7) ⟨6652339380285463999135,6652342964198262337302,24764701567910,24764716664569,Data.p0837,true⟩) 6654642428583847062772 6654646013935707098947 24765082612594 24765097713349 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2885 ⟨6652339380285463999135,6652342964198262337302,24764701567910,24764716664569,Data.p0837,true⟩) 6654642428583847062772 6654646013935707098947 24765082612594 24765097713349 = true :=
  finish (i:=2885) mask leaf

end Psi094.Range34.Chunks.C0837
