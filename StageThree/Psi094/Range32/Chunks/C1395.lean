import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1395
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3999268864
theorem step0 : Link 3999268864 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3999268864 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3999268864 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3999268864 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3999268864 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1907 (select marks 3) ⟨4397254451656073591681,4397256741077192170162,24309513228341,24309524319112,p1395,true⟩) 4399558048243495534596 4399560339180439844452 24310089640950 24310100735817 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1907 ⟨4397254451656073591681,4397256741077192170162,24309513228341,24309524319112,p1395,true⟩) 4399558048243495534596 4399560339180439844452 24310089640950 24310100735817 = true :=
  Parallel.done (i:=1907) mask leaf

end Psi094.Range32.Chunks.C1395
