import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1434
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4081057792
theorem step0 : Link 4081057792 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4081057792 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4081057792 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4081057792 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4081057792 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1946 (select marks 3) ⟨4487154989310792307181,4487157337121253766135,24331772370076,24331783620591,p1434,true⟩) 4489459161847010044288 4489461510775292617849 24332337233649 24332348488260 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1946 ⟨4487154989310792307181,4487157337121253766135,24331772370076,24331783620591,p1434,true⟩) 4489459161847010044288 4489461510775292617849 24332337233649 24332348488260 = true :=
  Parallel.done (i:=1946) mask leaf

end Psi094.Range32.Chunks.C1434
