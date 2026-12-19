import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1446
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4106223616
theorem step0 : Link 4106223616 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4106223616 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4106223616 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4106223616 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4106223616 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1958 (select marks 3) ⟨4514823969498736696879,4514826333952491759662,24338531655119,24338542954786,p1446,true⟩) 4517131191324978061761 4517133557360768657141 24339093057679 24339104361442 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1958 ⟨4514823969498736696879,4514826333952491759662,24338531655119,24338542954786,p1446,true⟩) 4517131191324978061761 4517133557360768657141 24339093057679 24339104361442 = true :=
  Parallel.done (i:=1958) mask leaf

end Psi094.Range32.Chunks.C1446
