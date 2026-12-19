import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0022
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4341104640
theorem step0 : Link 4341104640 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4341104640 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4341104640 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4341104640 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4341104640 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2070 (select marks 3) ⟨4773099150419462217037,4773101673647155999567,24399691787151,24399703545570,Data.p0022,true⟩) 4775397589755594752057 4775400114139951024809 24400222821493 24400234584008 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2070 ⟨4773099150419462217037,4773101673647155999567,24399691787151,24399703545570,Data.p0022,true⟩) 4775397589755594752057 4775400114139951024809 24400222821493 24400234584008 = true :=
  finish (i:=2070) mask leaf
end Psi094.Range34.Chunks.C0022
