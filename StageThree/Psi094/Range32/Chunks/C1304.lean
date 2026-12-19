import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1304
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3808428032
theorem step0 : Link 3808428032 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3808428032 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3808428032 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3808428032 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3808428032 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1816 (select marks 3) ⟨4187443532237520894706,4187445698549478814445,24255752775090,24255763493125,p1304,true⟩) 4189749615879889511547 4189751783769967805060 24256358063996 24256368786127 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1816 ⟨4187443532237520894706,4187445698549478814445,24255752775090,24255763493125,p1304,true⟩) 4189749615879889511547 4189751783769967805060 24256358063996 24256368786127 = true :=
  Parallel.done (i:=1816) mask leaf

end Psi094.Range32.Chunks.C1304
