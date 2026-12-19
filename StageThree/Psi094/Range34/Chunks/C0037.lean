import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0037
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4372561920
theorem step0 : Link 4372561920 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4372561920 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4372561920 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4372561920 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4372561920 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2085 (select marks 3) ⟨4807693659916319114591,4807696200588787586126,24407630497210,24407642317069,Data.p0037,true⟩) 4809995190029513907230 4809997731865265254401 24408157712057 24408169536012 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2085 ⟨4807693659916319114591,4807696200588787586126,24407630497210,24407642317069,Data.p0037,true⟩) 4809995190029513907230 4809997731865265254401 24408157712057 24408169536012 = true :=
  finish (i:=2085) mask leaf
end Psi094.Range34.Chunks.C0037
