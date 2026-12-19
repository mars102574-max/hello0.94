import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1212
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3615490048
theorem step0 : Link 3615490048 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3615490048 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3615490048 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3615490048 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3615490048 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1724 (select marks 3) ⟨3975258529255137526576,3975260577031158009914,24198590366177,24198600707380,p1212,true⟩) 3977569210328083925306 3977571259418704652351 24199227946668 24199238291967 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1724 ⟨3975258529255137526576,3975260577031158009914,24198590366177,24198600707380,p1212,true⟩) 3977569210328083925306 3977571259418704652351 24199227946668 24199238291967 = true :=
  Parallel.done (i:=1724) mask leaf

end Psi094.Range32.Chunks.C1212
