import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0807
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5987368960
theorem step0 : Link 5987368960 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5987368960 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5987368960 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5987368960 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5987368960 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5987368960 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5987368960 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5987368960 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5987368960 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2855 (select marks 7) ⟨6583199886030234386184,6583203426899162965518,24753208385207,24753223358986,Data.p0807,true⟩) 6585498622960221080892 6585502165255092907947 24753593433191 24753608411066 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2855 ⟨6583199886030234386184,6583203426899162965518,24753208385207,24753223358986,Data.p0807,true⟩) 6585498622960221080892 6585502165255092907947 24753593433191 24753608411066 = true :=
  finish (i:=2855) mask leaf

end Psi094.Range34.Chunks.C0807
