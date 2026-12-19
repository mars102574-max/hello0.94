import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1305
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3810525184
theorem step0 : Link 3810525184 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3810525184 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3810525184 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3810525184 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3810525184 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1817 (select marks 3) ⟨4189749615879889511547,4189751783769967805060,24256358063996,24256368786127,p1305,true⟩) 4192050529932058124262 4192052698895439587255 24256963019868 24256973746095 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1817 ⟨4189749615879889511547,4189751783769967805060,24256358063996,24256368786127,p1305,true⟩) 4192050529932058124262 4192052698895439587255 24256963019868 24256973746095 = true :=
  Parallel.done (i:=1817) mask leaf

end Psi094.Range32.Chunks.C1305
