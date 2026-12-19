import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1288
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3774873600
theorem step0 : Link 3774873600 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3774873600 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3774873600 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3774873600 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3774873600 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1800 (select marks 3) ⟨4150548117852173444769,4150550262057417381252,24246022558510,24246033211009,p1288,true⟩) 4152855483228219252042 4152857628665284118286 24246633226291 24246643882886 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1800 ⟨4150548117852173444769,4150550262057417381252,24246022558510,24246033211009,p1288,true⟩) 4152855483228219252042 4152857628665284118286 24246633226291 24246643882886 = true :=
  Parallel.done (i:=1800) mask leaf

end Psi094.Range32.Chunks.C1288
