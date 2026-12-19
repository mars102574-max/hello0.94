import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1433
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4078960640
theorem step0 : Link 4078960640 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4078960640 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4078960640 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4078960640 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4078960640 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1945 (select marks 3) ⟨4484850042977399207408,4484852389669999156867,24331207216158,24331218462577,p1433,true⟩) 4487154989310792307181 4487157337121253766135 24331772370076 24331783620591 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1945 ⟨4484850042977399207408,4484852389669999156867,24331207216158,24331218462577,p1433,true⟩) 4487154989310792307181 4487157337121253766135 24331772370076 24331783620591 = true :=
  Parallel.done (i:=1945) mask leaf

end Psi094.Range32.Chunks.C1433
