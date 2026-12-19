import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1388
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3984588800
theorem step0 : Link 3984588800 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3984588800 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3984588800 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3984588800 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3984588800 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1900 (select marks 3) ⟨4381115503910910090657,4381117784177493144625,24305469856692,24305480918791,p1388,true⟩) 4383419786945443561951 4383422068719670151699 24306048392375 24306059458570 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1900 ⟨4381115503910910090657,4381117784177493144625,24305469856692,24305480918791,p1388,true⟩) 4383419786945443561951 4383422068719670151699 24306048392375 24306059458570 = true :=
  Parallel.done (i:=1900) mask leaf

end Psi094.Range32.Chunks.C1388
