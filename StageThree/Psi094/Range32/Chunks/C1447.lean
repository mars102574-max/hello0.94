import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1447
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4108320768
theorem step0 : Link 4108320768 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4108320768 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4108320768 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4108320768 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4108320768 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1959 (select marks 3) ⟨4517131191324978061761,4517133557360768657141,24339093057679,24339104361442,p1447,true⟩) 4519441594102446362549 4519443961493478882704 24339654173736 24339665481595 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1959 ⟨4517131191324978061761,4517133557360768657141,24339093057679,24339104361442,p1447,true⟩) 4519441594102446362549 4519443961493478882704 24339654173736 24339665481595 = true :=
  Parallel.done (i:=1959) mask leaf

end Psi094.Range32.Chunks.C1447
