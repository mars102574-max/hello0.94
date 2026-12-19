import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0729
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5823791104
theorem step0 : Link 5823791104 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5823791104 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5823791104 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5823791104 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5823791104 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5823791104 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5823791104 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5823791104 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5823791104 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2777 (select marks 7) ⟨6403328580638536622643,6403332010812216601871,24722751409585,24722766063876,Data.p0729,true⟩) 6405637308547328259072 6405640740125776925175 24723147270871 24723161929258 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2777 ⟨6403328580638536622643,6403332010812216601871,24722751409585,24722766063876,Data.p0729,true⟩) 6405637308547328259072 6405640740125776925175 24723147270871 24723161929258 = true :=
  finish (i:=2777) mask leaf

end Psi094.Range34.Chunks.C0729
