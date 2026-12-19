import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1289
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3776970752
theorem step0 : Link 3776970752 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3776970752 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3776970752 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3776970752 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3776970752 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1801 (select marks 3) ⟨4152855483228219252042,4152857628665284118286,24246633226291,24246643882886,p1289,true⟩) 4155162470077163954838 4155164617070296676897 24247243555097 24247254215788 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1801 ⟨4152855483228219252042,4152857628665284118286,24246633226291,24246643882886,p1289,true⟩) 4155162470077163954838 4155164617070296676897 24247243555097 24247254215788 = true :=
  Parallel.done (i:=1801) mask leaf

end Psi094.Range32.Chunks.C1289
